# Changelog

## 0.4.6 — 2026-12-14

Judgment families the caller defines (OpenSpec change `add-given-judgment-families`).

### Added
- `#given <family> = <LeanFn>.` in an `#lf` file binds a judgment family to a Lean function into `Prop`. `lf_export` emits no inductive for it, applies `<LeanFn>` where it occurs, and rejects a constant that targets it, naming the constant. A signature without `#given` exports byte for byte as before.
- Leaf proofs from the caller: `certifyProof` takes `leaf : Expr → Option Expr`. Where a recorded proof reaches an atom of a given family, the certificate uses what `leaf` returns; `none` fails the certificate naming the atom and adds nothing. `LExp.leaf` and `LExp.leaves` list the atoms in order of first use without repeats.
- Through `Elpi.Host`: `lfExportSource`, `lfCertify` and `LFCertificate`; `LFResult` carries the goal's family and arguments and the proof as engine terms.
- `tests/LF/Given.lean`.

## 0.4.5 — 2026-12-12

Two ELPI 1.18 gaps closed and the upstream ELPI 3.9 to 4.0 additions that keep every 1.18 program (OpenSpec change `add-upstream-extensions`).

### Added
- `new_int N`: a counter per query that backtracking does not reset, as in ELPI 1.18. `reset_new_int N` (ELPI 4.0) sets it, so the next `new_int` gives `N + 1`.
- Float functions in `is` (ELPI 3.9): `exp`, `tan`, `arcsin`, `arccos`, `arctan2 Y X`, `pow X Y`, and `string_to_real S` (a string that is not a float is a runtime error). They are not declared in the prelude, so a program that defines `exp` itself keeps it.
- Spilling in a clause head (ELPI 3.9): `p X {f X}.` is `p X V :- f X V.`
- `:autospill` (ELPI 3.9): spills every call to a declared predicate that misses only its last argument and stands where a non-function value is expected.
- `lean-elpi -parse-clause`: prints the clauses read from standard input back through the host API's parse-only view.
- `tests/Core/Upstream.lean`; corpus programs `decl_order` and `new_int`.

### Performance
- Store compaction (`Elpi/Core/Compact.lean`, OpenSpec requirement "Store compaction"): between steps, a query run through the runtime library renumbers the variables created since the newest choice point that its goals still reach and frees the rest with their bindings. `map_list` peaks at 89 MB instead of 1.4 GB. `Machine` has two new fields, `gcBase` (default `none`: off) and `gcNext`; `prepareTm` and `prepareRaw` turn it on.
- A unification variable costs two array slots and no object (`Store.levels`, the `unassigned` marker in `Store.assign`, names in the sparse `Store.vnames`), and a failed clause attempt records a `Store.Mark` instead of copying the store. Peak memory falls 10 to 30% on the other benchmark programs.
- `:index` predicates and their hypotheses are bucketed by the hash of their first indexed argument: `index2` and `dt` run more than twice as fast.
- Relocation and substitution return unchanged subterms as they are.
- Results: `tests/bench/results/2026-12-12-optimize-memory.json`.

### Changed
- `Store.info` is replaced by `Store.levels` and `Store.vnames`; `Store.assign` holds `Term`s, with `unassigned` for an unbound variable (`Store.get`, `isUnassigned`; `lookup?` is kept).
- A type constructor needs no `kind` declaration, as in ELPI 1.18, and the kinds and abbreviations of a load are registered before its types and predicates. The upstream test `pnf` now passes: 53 of 114 upstream tests, 40 of 42 corpus programs.
- `Step.exhausted` carries the `new_int` counter (a third field, default 0). Code that matches `.exhausted c f` must add a pattern for it.
- Documentation, README and site: LeanElpi is described as a Lean port inspired by the OCaml ELPI, not as clean-room, with credits to ELPI's authors and a table of pinned versions. `scripts/install-oracle.sh` pins OCaml 4.14.2, which the published results were measured with. Benchmark results record the LeanElpi version, commit, Lean, OCaml and Python versions.

## 0.4.4 — 2026-12-12

What Metastrudel's reasoner needs from the host API (OpenSpec change `add-host-api`, requirement "Host predicates in sliced runs").

### Added
- `Host.declareHost p name sigSrc`: declare a host predicate on a compiled program, through `Elpi.Host` (it was `CompiledProgram.declareHost`, in `Elpi.Runtime.Api`).
- `Host.HostFn` and `Host.runSliceIO fn q n`: run at most `n` steps of a query in `IO` and return the slice with the fuel it used (the total over a run does not depend on the slice size), answering calls to declared host predicates with a Lean function. A call is one resolution step; no row fails the call; an error ends the run with an error that names the predicate. For a `HostFn` that is a function of its arguments, slices of any size give the same solutions in the same order as one run. `Host.solveSlicedIO` runs every solution; `Host.ResultTerm.toTermIn` turns a host value into a term over fixed symbols.
- `Elpi.Host.LF`: `Host.lfLoad name src hostFams` loads an LF signature and declares judgment families as host judgments; `Host.lfSolveIO fn lp goal fuel` solves an LF goal for its first answer under the signature's strategy and returns the proof term, the goal's bindings, the fuel used and the host atoms the proof used (`lf.leaf fam [args]`). Proof terms with binders come back with `ResultTerm.lam` for each λ.
- `tests/Host/HostPreds.lean`, `tests/Host/LF.lean`.

### Changed
- `Host.Query` carries `ioEnv` and `hostPreds` beside `env`, so a query can run in `IO`. Code that builds a `Query` by hand (not through `buildGoal` or `parseGoal`) must add them.

## 0.4.3 — 2026-12-04

What Metastrudel's query codec needs from the host API (OpenSpec change `add-host-api`, requirements "Parse-only clause AST" and "Printed clause AST").

### Added
- `Host.parseAst units : Except Error (Ast.Program × List Ast.Unsupported)`: the public clause AST of source units without compiling or type-checking them, plus every construct the AST does not represent, each with its kind and position (`Ast.Unsupported`, kinds listed in `Ast.Unsupported.kinds`: `kind-decl`, `type-decl`, `pred-decl`, `typeabbrev`, `accumulate`, `namespace`, `constraint-block`, `chr-rule`, `macro`, `clause-name`, `clause-attribute`, `non-predicate-head`, `spill`, `hypothetical-pi`, `lean-quote`). Nothing is dropped silently; `accumulate` is not resolved; builtins are the engine's native predicates.
- `Host.parseGoalAst text : Except Error (Ast.Goal × List Ast.Unsupported)` for a goal text (a leading `?-` and a trailing `.` are allowed).
- `Ast.Term.print`, `Ast.Goal.print`, `Ast.Clause.print`, `Ast.Program.print`: ELPI source for the AST, parenthesised by the parser's operator table, one spelling per value; what `parseAst` reads with nothing unsupported prints back to text that it reads to the same AST. `Goal.toTerm`, `Clause.sameSource`, and `BEq` on `Ast.Term`, `Ast.Goal` and `Ast.Hyp` (floats compared by bits).
- `tests/Host/ParsePrint.lean`: a round-trip corpus, 400 generated goals and 200 generated clauses, and one test per unsupported kind.
- Parser operators for Metastrudel's query DSL: infix `!=` (non-associative, with `=`), infix `M |- G` (right-associative, with `=>`), and prefix `\+ G` (its operand binds tighter than `,`, `;` and `=>`; the AST reads it as `not`). `|-` is one token only when no digit follows, so `[H | -1]` keeps its list tail. The engine defines none of them as predicates.

## 0.4.2 — 2026-10-31

What Marien's tracer bullet needed from the host API (OpenSpec change `add-host-api`, requirements "Host libraries for accumulate" and "Goals parsed from text").

### Added
- Host libraries: `Host.loadUnits` and `Host.ast` take `libs`, named sources that `accumulate` resolves before the embedded libraries (a host's stored modules); `Host.ast` takes a `view` that picks the units and libraries it shows; `Host.accumulates` lists a unit's accumulated names without loading them.
- `Host.parseGoal`: a goal written as text, with errors located in unit `<goal>`.
- `Host.reservedNames`: the keywords and library names a host must not generate.

## 0.4.1 — 2026-10-31

The first published 0.4 release. The tag `v0.4.0` was never published: its macOS arm64 build ran on the retired `macos-14` runner image, so the release workflow skipped every registry.

### Added
- Host predicates over the C ABI (OpenSpec change `add-host-callbacks`): `leanelpi_declare` declares a predicate from signature text on a new handle, and `leanelpi_solve_host` answers every call to it through a `leanelpi_host_fn` callback, synchronously on the calling thread. The callback gets the arguments as JSON term trees and returns `{"rows":[[term,...],...]}` (one term per output argument) or `{"error":"..."}` in a `malloc`'d string; `NULL` means no rows. Lean side: `CompiledProgram.declareHost`, `Elpi.Ffi.hostBuiltin`.
- Structured answers: each solution of `leanelpi_solve` and `leanelpi_solve_host` carries `"terms"`, the bindings as trees (`{"c":..,"a":[..]}`, `{"i":..}`, `{"f":..}`, `{"s":..}`, `{"v":..}`, `{"o":..}`), and both answers report `"fuelUsed"`.
- Rust crate: `Term` (serde to and from the tree), `Solution::terms`, `HostRun`, `Program::declare`, `Program::solve_host` with a closure (panics become errors), `Error::is_out_of_fuel` and `Error::message`; tests in `bindings/rust/tests/host.rs`.
- Python package: `Solution.terms` (decoded to `int`, `float`, `str`, `list`, `Const`, `App`, `Var`, `Opaque`), `Program.declare`, `Program.solve_host` / `solve_host_all` (`HostRun`) / `first_host` with a dict of functions of the input arguments or one `host(name, args)` function (exceptions become `ElpiError` with the original as `__cause__`; outputs whose Python type cannot have the declared type are rejected), `ElpiError.out_of_fuel`; tests in `bindings/python/tests/test_host.py`.
- Host API `Elpi.Host` (OpenSpec change `add-host-api`): `predSig?`, `loadUnits` with located diagnostics, `buildGoal` from terms, `runSlice`/`solveSliced` with resumable fuel slices and structured `ResultTerm` solutions (with a JSON form), `addFacts` for ground facts as terms, and `ast`, a public clause AST. Proofs: `ResultTerm.json_roundtrip`, `TyTerm.beq_iff_eq`, `addFacts_atomic`.
- `Step.paused` and `Machine.reserve`: a run in slices pauses at a slice boundary and resumes the same search.
- `CompiledProgram.addDeclsAt`: type errors with their positions.

### Changed
- Running out of fuel through the C ABI fails with a message starting with `out of fuel` (was `resource error: out of fuel`).
- Rust: `Solution` no longer implements `Eq` (it holds `Term`, which can hold a float); `PartialEq` stays.
- The release workflow builds darwin-arm64 on `macos-15` (`macos-14` is retired on 2026-11-02).
- `PredDB.ofArray` groups clauses by first-argument key in linear time; loading many clauses that share a key was quadratic (10⁶ facts: 486 s to 1 s).

## 0.3.3 — 2026-10-16

### Added
- ELPI 1.18 syntax (OpenSpec change `close-compat-gaps`): `macro @name X :- body.`, `pi x y z\ body` and `sigma x y\ body`, blanks before a binder's backslash, a trailing comma in a list, `:index (...)` before a declaration.
- Integer-keyed `std.int.map` and `std.int.set` insert, find and remove natively (`IntAvl`); `set_ho` 72 s to 3 s.
- `:index (d1 … dn)` on a `pred` declaration is used (OpenSpec change `add-deep-indexing`): a call is offered only the clauses and hypotheses whose indexed arguments do not clash with its own to that depth. `dt` 18 s to 4 s, `index2` 47 s to 6 s.
- Library: `std.int.map`, `std.int.set`, `std.time` and the `gettimeofday` builtin; `std.map` is now a balanced tree with the type `std.map K V`.
- `tests/Core/Compat.lean`; the benchmark covers every ELPI performance program.

### Changed
- An undeclared constant in a program that declares no types is a warning (printed by the CLI), as in ELPI; programs that declare types keep the error.
- The unifier's fast path scans at most 256 nodes of the term it binds a variable to (cyclic or out-of-scope bindings of larger terms are no longer caught; ELPI never checks).
- Lake rebuilds the library when `lib/elpi/*.elpi` changes.
- Upstream suite: 52 of 114 pass (was 43).

## 0.3.2 — 2026-10-15

### Changed
- Engine speed (OpenSpec change `optimize-clause-selection`): clauses are compiled at load time (head argument array, flat body goals); each first-argument key keeps a ready candidate array; hypotheses are indexed by predicate and key; dereferencing relocates and β-reduces a λ-term in one pass (`Term.applyAtFrom`); clause instantiation keeps ground subterms shared; head matching and the unifier allocate one record per step. On ELPI's performance programs the geometric-mean slowdown against ELPI went from 2.4 to 1.9 times and the worst case (`lambda3`) from 10.5 to 4.6. Conformance results are unchanged.

### Added
- `tests/Core/ClauseSelection.lean`; benchmark results `tests/bench/results/2026-10-15-clause-selection.json`; decision "Allocate less than OCaml"; blog post "What we took from ELPI's runtime to close the gap".

## 0.3.1 — 2026-10-15

### Added
- Benchmark harness `tests/bench/run.py` (LeanElpi, ELPI 1.18 and Teyjus on ELPI's performance programs), its results, and the blog posts "How compatible and how fast is LeanElpi?" and "Why LeanElpi was 30 times slower than ELPI, and what fixed it".
- `tests/Core/Scaling.lean`: guards against the engine copying its store or a term.
- Hypotheses added with `=>` are indexed by head and first argument (`Key.bound` for eigenvariables).

### Changed
- Engine speed and memory (OpenSpec change `optimize-engine-store`): head matching binds clause variables directly; the binding store is an array with an undo trail and choice points keep a checkpoint; a first-order fast path in the unifier; β-reduction substitutes all arguments in one pass. On ELPI's performance programs the geometric-mean slowdown against ELPI went from 31 times to 3 and peak memory from gigabytes to about 100 MB. Conformance results are unchanged.
- The requirement "Persistent store" states the behaviour (value semantics, restore on backtracking), not the representation; the design paper, the decision record and the performance section were updated.

## 0.3.0 — 2026-10-15

### Added
- Language bindings (`language-bindings` capability): Python (`ctypes`), Node.js (`koffi`, with TypeScript types) and Rust, over a handle-and-string C ABI (`Elpi/Ffi.lean`, `ffi/leanelpi.h`).
- `scripts/build-ffi.sh`: `libleanelpi` for macOS (runtime linked in, one file) and Linux (with `libleanshared` beside it).
- Packaging and release: platform wheels, per-platform npm packages under the `@lean-elpi` scope, the `leanelpi` crate, `scripts/package-*.sh`, `scripts/check-versions.sh`, `.github/workflows/release.yml` and `PUBLISHING.md`.
- Book chapter "From Python, Node.js and Rust".

## 0.2.0 — 2026-10-15

### Added
- Lean/ELPI type bridge (`lean-interop` capability): `elpi_data`, `elpi_extern` (total, `partial`, `many`), `#elpi_signature`.
- `lean.env.indt` and `lean.add_inductive` builtins (the Lean analogue of Coq-Elpi's `coq.env.indt` / `coq.env.add-indt`).
- Book chapter "Sharing types between Lean and λProlog", blog post, design paper `tg.md/papers/interop.md`.
- Package metadata (description, keywords, license, readme) for Lake and Reservoir.

### Changed
- `deriving Elpi` supports type parameters (ELPI type variables `A`, `B`, …) and nested occurrences.
- Derived declarations are loaded before registered builtin signatures, so builtins can mention derived types.

### Fixed
- `deriving Elpi` failed on every recursive type.

## 0.1.0 — 2026-10-14

First release: ELPI 1.18 engine, constraints and CHR, Lean integration, LF layer, upstream compatibility suite, documentation site.

## Why

A review of upstream ELPI (v3.9.0 to v4.1.1, December 2026) against LeanElpi on main found two gaps in the ELPI 1.18 dialect itself and a handful of small upstream additions that extend the language without changing the meaning of any 1.18 program:

- **1.18 gaps.** The oracle accepts a type that is used before its `kind` declaration (`type a t.  kind t type.`); LeanElpi rejects it with `unknown type 't'`. The oracle has the builtin `new_int`, a counter that backtracking does not reset; LeanElpi reports it as an undeclared constant.
- **Upstream additions that 1.18 rejects or only warns about.** `{ }` in a clause head and the `:autospill` rule attribute (v3.9.0) are errors in 1.18. The float functions `exp`, `tan`, `arcsin`, `arccos`, `arctan2`, `pow` and `string_to_real` (v3.9.0) and the builtin `reset_new_int` (v4.0.0) are undeclared constants in 1.18. The `-parse-clause` REPL flag (v3.9.0) prints the AST of one clause, which LeanElpi's host API already computes.

**Depends on:** `add-host-api` (the parse-only clause AST that `-parse-clause` prints).

## What Changes

- **Declarations in any order.** Every `kind` and `typeabbrev` of a load is registered before any `type` or `pred` of the same load is checked, so a type may be used before its `kind` declaration, as in the oracle.
- **`new_int N`** gives the next value of a counter that starts at 0 for each query, so the first call gives 1. Backtracking does not reset the counter. **`reset_new_int N`** sets the counter so that the next `new_int` gives `N + 1`.
- **Float functions in `is`:** `exp`, `tan`, `arcsin`, `arccos`, `arctan2 Y X`, `pow X Y` and `string_to_real S`. A string that is not a float is a runtime error.
- **Spilling in a clause head:** `p X {f X}.` stands for `p X V :- f X V.`, and `p X {f X} :- B.` for `p X V :- f X V, B.`. The spilled calls run first, in left-to-right order.
- **`:autospill`** before a clause spills every call to a declared predicate that is missing exactly its last argument and stands where a non-function value is expected, as if it were written `{…}`.
- **`lean-elpi -parse-clause`** reads one clause from standard input and prints its AST, the host API's `parse-only` view.

Namespace blocks that see each other's declarations (v4.1.0) and errors for comparisons on non-numbers (v4.1.0) are left out, because both change what existing 1.18 programs do. Functional predicates (`func`) and the determinacy checker (v3.0.0) are a dialect change for a later milestone.

## Capabilities

### Modified Capabilities
- `elpi-typechecker`: declarations in any order within a load.
- `elpi-core-engine`: fresh integers, float functions, head spilling and automatic spilling.
- `elpi-cli`: `-parse-clause`.
- `elpi-libraries`: the standard library is described as LeanElpi's own, no longer as clean-room ([[decisions#Port inspired by the OCaml ELPI]]).

## Impact

**Motivating decisions:** [[decisions#ELPI 1.18 dialect]] for the two gaps. A new decision, [[decisions#Upstream extensions that keep 1.18 programs]], admits upstream features that 1.18 rejects or only warns about.

**Components changed:** [[components#Parser]] (attributes, head spilling, automatic spilling), [[components#Type checker]] (declaration order), [[components#Core builtins]] (calc functions, `new_int`), [[components#Persistent substitution]] (the counter survives `undo`), [[components#CLI]] (`-parse-clause`).

**Milestone:** M1 (core dialect).

**Verification:** Lean golden tests in `tests/Core/Upstream.lean`. Corpus programs for the two 1.18 gaps go in `tests/conformance/corpus/`. The upstream suite and benchmark must show no regressions.

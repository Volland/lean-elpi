# Contributing

## Working from upstream ELPI

LeanElpi is a Lean port inspired by the OCaml [ELPI](https://github.com/LPCIC/elpi) of Claudio
Sacerdoti Coen and Enrico Tassi (`tg.md/decisions.md#Port inspired by the OCaml ELPI`). It is
not a clean-room implementation: its design learned from upstream's documentation, papers,
runtime and test suite. Upstream ELPI is LGPL-2.1, LeanElpi is Apache-2.0. So:

- **Credit upstream.** When a design follows upstream, say so in the change's design document
  and, where it helps readers, in the code comment.
- **Keep upstream files apart.** Copies of upstream test programs live in
  `tests/upstream/sources/` with upstream's license (`LICENSE-ELPI`); nothing from upstream is
  copied into `Elpi/` or `lib/elpi/` without the maintainer's agreement on its license.
- **The oracle decides 1.18 behaviour.** Behaviour is checked against runs of the installed
  ELPI 1.18.2 (`scripts/install-oracle.sh`) and the specs in `openspec/`. Newer upstream
  features follow `tg.md/decisions.md#Upstream extensions that keep 1.18 programs`.

The conformance corpus (`tests/conformance/corpus/`) is written by this project. When the
oracle's behaviour differs from a spec, record the decision in
`tests/conformance/divergences.md` and fix the spec in a change.

## Workflow

- Specs first: requirements live in `openspec/`, explained in `tg.md/`; code gets
  `-- @tg: implements:: [[openspec:…]]` edges and tests get `-- @tg: verifies:: [[…]]`.
- `lake build && lake test && lake run conformance` must pass; run `tg check` and
  `tg trace <capability> --gaps` before finishing a change.
- `scripts/check-core-imports.sh` keeps `Elpi/Core` free of `Lean.Meta`/`Lean.Elab`.

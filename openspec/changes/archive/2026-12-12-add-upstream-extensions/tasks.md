## 1. ELPI 1.18 gaps

- [x] 1.1 Type constructors need no `kind`; `Typecheck.checkSignatures` registers kinds and abbreviations first; use it in `addDeclsAt`; annotate `implements:: [[openspec:elpi-typechecker#Declarations in any order]]`
- [x] 1.2 `new_int` with a `Store.newInt` counter kept by `undo` and carried out of `findall`; `reset_new_int`; `pred` declarations for both in the prelude; annotate `implements:: [[openspec:elpi-core-engine#Fresh integers]]`
- [x] 1.3 Corpus programs `decl-order.elpi` and `new_int.elpi` in `tests/conformance/corpus/`, recorded against the oracle

## 2. Upstream extensions

- [x] 2.1 Float functions and `string_to_real` in `eval`, by name, without prelude types; annotate `implements:: [[openspec:elpi-core-engine#Float functions]]`
- [x] 2.2 Head spilling in `elimClause`; annotate `implements:: [[openspec:elpi-core-engine#Spilling in clause heads]]`
- [x] 2.3 `:autospill` attribute in `Attrs` and the parser; `autospill` rewrite in `addDeclsAt`; annotate `implements:: [[openspec:elpi-core-engine#Automatic spilling]]`
- [x] 2.4 `lean-elpi -parse-clause`; annotate `implements:: [[openspec:elpi-cli#Parse a single clause]]`

## 3. Tests

- [x] 3.1 `tests/Core/Upstream.lean`: one `#guard_msgs` test per scenario, each annotated `verifies:: [[openspec:<capability>#<Requirement>#<Scenario>]]`
- [x] 3.2 CLI scenarios for `-parse-clause` in the test driver
- [x] 3.3 `lake test`, the conformance corpus and the upstream suite: no regressions

## 4. Knowledge graph

- [x] 4.1 Decision `Upstream extensions that keep 1.18 programs` in `tg.md/decisions.md`; update the Parser, Type checker, Core builtins and CLI components
- [x] 4.2 Sync the delta specs into `openspec/specs/` and archive the change
- [x] 4.3 `tg check` and `tg trace <capability> --gaps` for the three capabilities; close every gap

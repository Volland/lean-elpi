## Context

LeanElpi targets the ELPI 1.18 dialect, and the 1.18 oracle is the reference for every behaviour it defines ([[decisions#ELPI 1.18 dialect]]). Upstream has since reached v4.1.1. Most of what it added is tooling (a language server, `elpi.toml` packages) or a dialect change (`func`, determinacy). A few additions are small, and 1.18 either rejects them or treats their names as undeclared constants. This change takes those additions and closes two 1.18 gaps found in the same review.

## Decisions

### D1. Upstream extensions must keep every 1.18 program's meaning

New decision: [[decisions#Upstream extensions that keep 1.18 programs]]. An upstream feature is taken only when 1.18 rejects the program that uses it (a syntax or load error) or treats its names as undeclared constants. A program the oracle accepts without a warning then means the same in LeanElpi. The oracle cannot check these features, so Lean golden tests are their reference, written from upstream's changelog and manual.

*Rejected:* adopting v4.1.0 namespace resolution and comparison errors, because both change the answers of programs that 1.18 runs. Moving the dialect to 3.x, because that means replacing the oracle and losing differential testing for everything else.

### D2. Kinds and abbreviations are registered first

`checkSignature` is folded over a load's declarations in two passes. The first registers `kind` and `typeabbrev`, and the second registers `type` and `pred` in order. Abbreviation bodies are expanded only where they are used, so the order among abbreviations does not matter. The Host and Runtime APIs share one helper, `Typecheck.checkSignatures`.

*Rejected:* a lazy signature that resolves type names at clause-check time. That is a larger change, and it would move the errors for a misspelled type name from the declaration to its uses.

### D3. The `new_int` counter lives in the store and survives `undo`

`Store` gets a field `newInt : Nat`. `Store.undo` keeps the current value of the counter instead of the checkpoint's, and `findall` carries the counter out of its sub-run. A query starts at 0, so each query is deterministic, which matters inside Lean files where the same query runs again on every re-elaboration.

*Rejected:* a process-global `IO.Ref`, because answers would depend on what ran earlier in the same Lean server. A counter in the host monad, because the pure instance has no state to put it in.

### D4. Head spilling and autospill are rewrites before elaboration

Spilling is already a rewrite of the surface AST (`elimSpilling`). Head spilling extends `elimClause`: `{G}` in the head becomes a fresh clause variable `%Spill<n>`, and the calls are added to the front of the body. A bare fact gets a body. Autospill runs before `elimSpilling`, and it needs the arities from the signature, so it runs in `addDeclsAt` after the signature is built. It wraps a call `p a1 … ak` in `.spill` when `p` is a declared predicate with `k + 1` arguments and the parameter it fills is not a function type. A partial application passed to a higher-order argument (`std.map L (f 1) R`) is therefore left alone.

*Rejected:* type-directed elaboration inside the type checker. That would be exact for overloaded symbols, but the checker produces types, not terms, and changing that is out of proportion here.

```mermaid
sequenceDiagram
  participant P as Parser
  participant A as addDeclsAt
  participant AS as autospill
  participant SP as elimSpilling
  participant TC as Typecheck
  P->>A: decls (clause attrs carry autospill)
  A->>A: checkSignatures (kinds and abbrevs first)
  A->>AS: clause + arity of each predicate (only when :autospill)
  AS-->>A: clause with {…} inserted
  A->>SP: head and body spills to goals
  SP-->>A: spill-free clause
  A->>TC: checkProgram
```

### D5. `-parse-clause` reuses the host printer

The flag reads standard input, parses one clause with the host API's parse-only path, and prints it with `Elpi.Host.Print`. The output format is LeanElpi's own (a clause printed back as source), not upstream's raw OCaml AST dump, which is an implementation detail of upstream.

## Risks

- A spilled head variable that is also named in the body: the name `%Spill<n>` cannot be written in source, so it cannot clash with a user's variable.
- The float functions use Lean's `Float` (IEEE double), as ELPI uses OCaml's `float`. Printed results use the existing float printer.

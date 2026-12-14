## Why

A Lean program that certifies LF derivations over facts it owns (the first is Metastrudel, whose checking predicates are proved from facts listed out of a versioned graph store) needs the export to refer to fact judgments that it defines itself. In 0.4.x `lf_export` emits every judgment family of a signature as its own inductive in `Prop`, with one constructor per LF constant. The caller cannot say "this family is mine". So a certificate states derivability from the signature's own constants, not from a fact set that is built at check time.

Metastrudel builds `inductive Edb : Fact → Prop`, with one constructor per listed fact, when it checks a Certificate. It needs exported declarations that do not depend on the facts and that refer to the fact judgments through that constant, plus proof terms whose leaves are `Edb` constructors.

**Depends on:** the `Lean inductive export`, `Kernel-checked certificates` and `Defeq bridge` requirements of `elpi-lf` (bridges already map LF types such as ids and values to Lean types).

## What Changes

- **`#given <family> = <LeanFn>.`** A judgment family declared in an `#lf` file can be bound to a Lean function returning `Prop`, over the Lean types its index types bridge to. `lf_export` emits no inductive for a given family. Every occurrence of the family in a constructor's premises or conclusion becomes an application of `<LeanFn>`. The emitted declarations do not depend on how `<LeanFn>` is defined, so they are the same bytes whatever facts the caller later supplies.
- **Given families have no rules.** An LF constant whose target is a given family is rejected by `lf_export`, with an error naming the constant. During search, atoms of a given family are solved by host predicates or plain clauses as today.
- **Leaf proofs from the caller.** The certificate API takes `leaf : Atom → Option Lean.Expr`. When the recorded proof term reaches an atom of a given family, the exporter asks `leaf` for its proof. `none` fails the certificate with an error naming the atom, and nothing is added to the environment. The kernel checks the proofs `leaf` returns like any other subterm.
- **Leaves are reported.** The proof term API lists, in order and without duplicates, the given-family atoms a derivation uses (its leaves), so the caller can list exactly the facts it relied on.

## Capabilities

### Modified Capabilities
- `elpi-lf`: new requirements "Given judgment families", "Leaf proofs for given families" and "Leaves of a derivation".

## Impact

**Code:** the `#given` directive in the LF front end (`Elpi/LF/Check.lean`). Export: `Elpi/LF/Export.lean` (`exportSource` skips given families, `judgmentCtor`/`goalL` emit the bound function, `proofL` asks `leaf`). The certificate entry point in `Elpi/Lean/LFCommands.lean` and `Elpi/LF/ProofTerm.lean` (leaves).

**Compatibility:** additive. A signature without `#given` exports byte-for-byte as before.

**Release:** 0.6.0, or together with `add-sliced-host-predicates` in 0.5.0.

**Consumer:** Metastrudel `add-certified-checking` design D8 (tasks 4.3, 4.4, 7.4 and 8.3 are gated on this release).

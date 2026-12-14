## ADDED Requirements

### Requirement: Given judgment families

`#given <family> = <LeanFn>.` SHALL bind a judgment family to a Lean function into `Prop` over its bridged index types. `lf_export` SHALL emit no inductive for it, SHALL translate each of its occurrences to an application of `<LeanFn>`, and SHALL reject a constant that targets it, naming the constant. The export SHALL NOT depend on how `<LeanFn>` is defined.

#### Scenario: A given family is a parameter of the export
- **WHEN** an `#lf` file declares `#bridge id = Nat.`, `edge : id -> id -> type.`, `#given edge = Graph.Edge.`, `path : id -> id -> type.`, `path_one : path X Y <- edge X Y.` and `path_step : path X Z <- edge X Y <- path Y Z.`, and `lf_export g` runs in an environment where `Graph.Edge : Nat → Nat → Prop` is declared
- **THEN** namespace `G` has an inductive `Path : Nat → Nat → Prop` whose constructor `path_one` has the premise `Graph.Edge X Y`, and no declaration for `edge`

#### Scenario: Export bytes do not depend on the facts
- **WHEN** the signature above is exported twice, once with `Graph.Edge` defined as an inductive with two constructors and once with five
- **THEN** both exports produce the same source text

#### Scenario: Rules for a given family are rejected
- **WHEN** the signature above also declares `edge_ab : edge a b.` and `lf_export g` runs
- **THEN** it fails with an error naming `edge_ab`

### Requirement: Leaf proofs for given families

The certificate API SHALL take a function `leaf : Atom → Option Lean.Expr`. Where the recorded proof term proves an atom of a given family, the certificate SHALL use the expression `leaf` returns for that atom. If `leaf` returns `none`, the certificate SHALL fail with an error naming the atom, and no declaration SHALL be added. Soundness SHALL still rest only on the kernel, which checks the expressions `leaf` returns like any other subterm.

#### Scenario: Leaves become caller constructors
- **WHEN** `path 1 3` is solved over facts `edge 1 2` and `edge 2 3` given by a host predicate, and the certificate is built with a `leaf` that maps `edge a b` to `Graph.Edge.mk_a_b`
- **THEN** the kernel accepts the theorem `G.Path 1 3`, whose proof applies `path_step` to `Graph.Edge.mk_1_2` and `path_one Graph.Edge.mk_2_3`

#### Scenario: Missing leaf fails the certificate
- **WHEN** `leaf` returns `none` for `edge 2 3`
- **THEN** the certificate fails with an error naming `edge 2 3`, and no theorem is added

### Requirement: Leaves of a derivation

The proof term API SHALL list the given-family atoms a recorded derivation uses (its leaves), in the order of first use and without duplicates.

#### Scenario: Leaves are listed once
- **WHEN** a derivation of `path 1 3` uses `edge 1 2` twice and `edge 2 3` once
- **THEN** its leaves are `[edge 1 2, edge 2 3]`

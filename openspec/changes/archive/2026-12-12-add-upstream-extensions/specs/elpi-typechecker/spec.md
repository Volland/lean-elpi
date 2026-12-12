## ADDED Requirements

### Requirement: Declarations in any order
A type constructor used in a `type`, `pred` or `typeabbrev` declaration SHALL NOT need a `kind` declaration, as the ELPI 1.18 oracle accepts it. A use with no `kind` declaration anywhere in the load SHALL be a type constructor with as many arguments as that use gives. Every `kind` and `typeabbrev` of one load SHALL be registered before any `type` or `pred` of that load, so a declared kind's arity is checked even when the `kind` comes later. The oracle's answer is the reference.

#### Scenario: A type used before its kind
- **WHEN** the program `type a t.  kind t type.  main :- print a.` is loaded and `main` is solved
- **THEN** loading succeeds, standard output receives `a`, and the oracle agrees

#### Scenario: An abbreviation used before the kind it names
- **WHEN** the program `type a t.  typeabbrev u t.  type b u.  kind t type.  main :- print a b.` is loaded and `main` is solved
- **THEN** loading succeeds and standard output receives `a b`

#### Scenario: A type with no kind declaration
- **WHEN** the program `type app term -> term -> term.  type c term.  main :- X = app c c, print X.` is loaded and `main` is solved
- **THEN** loading succeeds and standard output receives `app c c`, as the oracle prints
- **AND** a clause that gives an `int` where a `term` is expected is still a type error

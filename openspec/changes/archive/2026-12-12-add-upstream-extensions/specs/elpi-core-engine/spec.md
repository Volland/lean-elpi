## ADDED Requirements

### Requirement: Fresh integers
The builtin `new_int N` SHALL unify `N` with the next value of a counter. The counter SHALL start at 0 for each query, so the first `new_int` gives 1, and SHALL increase by one at each call. Backtracking SHALL NOT reset the counter, and the counter SHALL keep the calls made inside `findall`. ELPI 1.18 defines `new_int`, and the oracle's answers are the reference. The builtin `reset_new_int N` (from upstream v4.0.0) SHALL set the counter to `N`, so the next `new_int` gives `N + 1`.

#### Scenario: Counter survives backtracking
- **WHEN** the query `(new_int X, print X, fail ; new_int Y, print Y), new_int Z, print Z` is solved
- **THEN** standard output receives `1`, `2` and `3` on three lines, as the oracle prints

#### Scenario: Reset sets the next value
- **WHEN** the query `new_int _, reset_new_int 10, new_int X` is solved
- **THEN** it succeeds with `X = 11`

#### Scenario: Each query starts again
- **WHEN** the query `new_int X` is solved twice against the same compiled program
- **THEN** both runs answer `X = 1`

### Requirement: Float functions
`is` SHALL evaluate the float functions of upstream v3.9.0, on floats: `exp X`, `tan X`, `arcsin X`, `arccos X`, `arctan2 Y X` (the angle of the point `(X, Y)`) and `pow X Y` (X to the power Y). `string_to_real S` SHALL evaluate to the float that the string `S` denotes, the inverse of `real_to_string`, and a string that does not denote a float SHALL be a runtime error. ELPI 1.18 does not define these functions. Their names SHALL NOT be declared in the prelude, so a program that defines a constant of the same name (upstream's `queens` defines a predicate `exp`) keeps its meaning.

#### Scenario: Float functions evaluate
- **WHEN** the queries `A is exp 0.0`, `B is pow 2.0 10.0`, `C is arctan2 1.0 1.0 * 4.0` and `D is tan 0.0 + arcsin 0.0 + arccos 1.0` are solved
- **THEN** they succeed with `A = 1.0`, `B = 1024.0`, `C` within 1e-9 of 3.14159265358979 and `D = 0.0`

#### Scenario: String to real
- **WHEN** the query `X is string_to_real "2.5"` is solved
- **THEN** it succeeds with `X = 2.5`
- **AND** the query `Y is string_to_real "abc"` raises a runtime error

### Requirement: Spilling in clause heads
A spilled subterm `{G}` in the head of a clause (from upstream v3.9.0) SHALL be replaced by a fresh clause variable `V`, and the call `G V` SHALL be added at the front of the clause body, in left-to-right order of the spilled subterms. A fact with a spilled head SHALL get a body made of those calls. ELPI 1.18 rejects such clauses.

#### Scenario: A fact with a spilled head argument
- **WHEN** the program `pred succ i:int, o:int.  succ X Y :- Y is X + 1.  pred two o:int.  two {succ 1}.` is loaded and `two N` is solved
- **THEN** it succeeds with `N = 2`

#### Scenario: A rule with a spilled head argument runs the spill first
- **WHEN** the program `pred succ i:int, o:int.  succ X Y :- Y is X + 1.  pred next i:int, o:int.  next X {succ X} :- print "body".` is loaded and `next 4 N` is solved
- **THEN** it succeeds with `N = 5` and standard output receives `body`

### Requirement: Automatic spilling
A clause preceded by the attribute `:autospill` (from upstream v3.9.0) SHALL be read as if every call `p A1 … Ak` in it were written `{p A1 … Ak}` when `p` is a declared predicate that takes `k + 1` arguments and the call stands, in its head or body, as an argument whose declared parameter type is not a function type. A call standing as a goal, and a partial application passed where a function or predicate is expected, SHALL be left unchanged. Without the attribute, a clause SHALL be read as before.

#### Scenario: Under-applied calls are spilled
- **WHEN** the program `pred succ i:int, o:int.  succ X Y :- Y is X + 1.  pred g i:int, o:int.  :autospill  g X Y :- Y = succ (succ X).` is loaded and `g 1 Y` is solved
- **THEN** it succeeds with `Y = 3`

#### Scenario: A higher-order argument is not spilled
- **WHEN** the program `pred add i:int, i:int, o:int.  add X Y Z :- Z is X + Y.  pred h o:list int.  :autospill  h L :- std.map [1, 2] (add 10) L.` is loaded and `h L` is solved
- **THEN** it succeeds with `L = [11, 12]`

#### Scenario: Without the attribute nothing is spilled
- **WHEN** the same `g` clause is loaded without `:autospill`
- **THEN** loading fails with a type error at `succ (succ X)`

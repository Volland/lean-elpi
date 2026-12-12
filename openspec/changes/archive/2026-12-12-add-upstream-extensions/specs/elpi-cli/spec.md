## ADDED Requirements

### Requirement: Parse a single clause
`lean-elpi -parse-clause` (after upstream v3.9.0's REPL flag) SHALL read one clause from standard input, parse it without loading or typechecking it, print it back as source in the form the host API's clause printer gives, and exit with status 0. A syntax error SHALL be printed to standard error with its position, and the exit status SHALL be non-zero.

#### Scenario: A clause is printed back
- **WHEN** `p X :- q X, X != 1.` is piped into `lean-elpi -parse-clause`
- **THEN** standard output receives the clause printed back by the host printer and the exit status is 0

#### Scenario: A syntax error is reported
- **WHEN** `p X :- .` is piped into `lean-elpi -parse-clause`
- **THEN** standard error receives a message with a line and column and the exit status is non-zero

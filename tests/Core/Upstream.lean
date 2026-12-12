import TestUtil
open Elpi TestUtil

/-!
Two ELPI 1.18 gaps (declarations in any order, `new_int`) and the upstream additions that
1.18 rejects or treats as undeclared constants: `reset_new_int`, the v3.9.0 float functions,
spilling in clause heads and `:autospill`.
-/

-- @tg: verifies:: [[openspec:elpi-typechecker#Declarations in any order#A type used before its kind]]
#eval show IO Unit from do
  let p ← load "type a t.\nkind t type.\nmain :- X = a, X = a."
  check ((← sols p "main").length == 1) "a type may be used before its kind"

-- @tg: verifies:: [[openspec:elpi-typechecker#Declarations in any order#An abbreviation used before the kind it names]]
#eval show IO Unit from do
  let p ← load "type a t.\ntypeabbrev u t.\ntype b u.\nkind t type.\nmain :- X = a, Y = b, X = a, Y = b."
  check ((← sols p "main").length == 1) "an abbreviation may name a kind declared later"

-- @tg: verifies:: [[openspec:elpi-typechecker#Declarations in any order#A type with no kind declaration]]
#eval show IO Unit from do
  let p ← load "type app term -> term -> term.\ntype c term.\nmain :- X = app c c, X = app c c."
  check ((← sols p "main").length == 1) "a type needs no kind declaration, as in the oracle"
  let e ← loadErr "type app term -> term -> term.\ntype c term.\nmain :- X = app c 1."
  check (hasSub e "int") s!"an int where a term is expected is still a type error: {e}"

-- @tg: verifies:: [[openspec:elpi-core-engine#Fresh integers#Counter survives backtracking]]
#eval show IO Unit from do
  let p ← load ""
  match ← sols p "(new_int X, fail ; new_int Y), new_int Z" with
  | [s] =>
    check (hasSub s "Y = 2") s!"backtracking does not reset the counter: {s}"
    check (hasSub s "Z = 3") s!"the counter keeps growing: {s}"
  | l => fail s!"expected one solution, got {l}"
  -- calls inside findall and not count too, as in the oracle
  match ← sols p "std.findall (new_int _, fail) _, not (new_int _, fail), new_int W" with
  | [s] => check (hasSub s "W = 3") s!"findall and not keep their calls: {s}"
  | l => fail s!"expected one solution, got {l}"

-- @tg: verifies:: [[openspec:elpi-core-engine#Fresh integers#Reset sets the next value]]
#eval show IO Unit from do
  let p ← load ""
  match ← sols p "new_int _, reset_new_int 10, new_int X" with
  | [s] => check (hasSub s "X = 11") s!"reset_new_int 10 makes the next value 11: {s}"
  | l => fail s!"expected one solution, got {l}"

-- @tg: verifies:: [[openspec:elpi-core-engine#Fresh integers#Each query starts again]]
#eval show IO Unit from do
  let p ← load ""
  let a ← sols p "new_int X"
  let b ← sols p "new_int X"
  check (a == ["X = 1"] && b == ["X = 1"]) s!"each query starts at 1: {a} {b}"

-- @tg: verifies:: [[openspec:elpi-core-engine#Float functions#Float functions evaluate]]
#eval show IO Unit from do
  let p ← load ""
  let q := "A is exp 0.0, B is pow 2.0 10.0, C is arctan2 1.0 1.0 * 4.0, " ++
    "D is tan 0.0 + arcsin 0.0 + arccos 1.0, E is abs (C - 3.14159265358979), E < 0.000000001"
  match ← sols p q with
  | [s] =>
    check (hasSub s "A = 1.0") s!"exp 0.0: {s}"
    check (hasSub s "B = 1024.0") s!"pow 2.0 10.0: {s}"
    check (hasSub s "D = 0.0") s!"tan, arcsin and arccos: {s}"
  | l => fail s!"expected one solution, got {l}"
  -- a program that defines its own `exp` keeps it (upstream's queens does)
  let p ← load "exp zero X (s zero).\nmain :- exp zero a R, R = s zero."
  check ((← sols p "main").length == 1) "a user predicate named exp is unaffected"

-- @tg: verifies:: [[openspec:elpi-core-engine#Float functions#String to real]]
#eval show IO Unit from do
  let p ← load ""
  match ← sols p "X is string_to_real \"2.5\", Y is string_to_real \"-1.25e2\"" with
  | [s] =>
    check (hasSub s "X = 2.5") s!"string_to_real 2.5: {s}"
    check (hasSub s "Y = -125.0") s!"string_to_real with an exponent: {s}"
  | l => fail s!"expected one solution, got {l}"
  check ((← queryError p "Y is string_to_real \"abc\"").isSome) "a malformed string is a runtime error"

-- @tg: verifies:: [[openspec:elpi-core-engine#Spilling in clause heads#A fact with a spilled head argument]]
#eval show IO Unit from do
  let p ← load "pred succ i:int, o:int.\nsucc X Y :- Y is X + 1.\npred two o:int.\ntwo {succ 1}."
  check ((← sols p "two N") == ["N = 2"]) "a spilled head argument of a fact"

-- @tg: verifies:: [[openspec:elpi-core-engine#Spilling in clause heads#A rule with a spilled head argument runs the spill first]]
#eval show IO Unit from do
  withTmp fun dir => do
    IO.FS.writeFile (dir / "h.elpi") ("pred succ i:int, o:int.\nsucc X Y :- Y is X + 1.\n" ++
      "pred next i:int, o:int.\nnext X {succ X} :- print \"body\".\nmain :- next 4 N, print N.\n")
    let (code, out, err) ← runCli #["-test", (dir / "h.elpi").toString]
    expectEq code 0 s!"exit status ({err})"
    expectEq out "body\n5\n" "the body runs and the head is bound by the spill"

-- @tg: verifies:: [[openspec:elpi-core-engine#Automatic spilling#Under-applied calls are spilled]]
#eval show IO Unit from do
  let p ← load ("pred succ i:int, o:int.\nsucc X Y :- Y is X + 1.\npred g i:int, o:int.\n" ++
    ":autospill\ng X Y :- Y = succ (succ X).")
  check ((← sols p "g 1 Y") == ["Y = 3"]) "nested under-applied calls are spilled"

-- @tg: verifies:: [[openspec:elpi-core-engine#Automatic spilling#A higher-order argument is not spilled]]
#eval show IO Unit from do
  let p ← load ("pred add i:int, i:int, o:int.\nadd X Y Z :- Z is X + Y.\npred h o:list int.\n" ++
    ":autospill\nh L :- std.map [1, 2] (add 10) L.")
  check ((← sols p "h L") == ["L = [11, 12]"]) "a partial application passed to std.map stays one"

-- @tg: verifies:: [[openspec:elpi-core-engine#Automatic spilling#Without the attribute nothing is spilled]]
#eval show IO Unit from do
  let e ← loadErr ("pred succ i:int, o:int.\nsucc X Y :- Y is X + 1.\npred g i:int, o:int.\n" ++
    "g X Y :- Y = succ (succ X).")
  check (hasSub e "succ") s!"without :autospill the clause is a type error: {e}"

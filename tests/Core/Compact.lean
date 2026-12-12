import TestUtil
open Elpi TestUtil

/-! Store compaction: a long run drops the variables nothing reaches, and nothing observable
changes. Each case also runs the same machine with compaction off, as the reference. -/

private def loopProgram : String := "type loop int -> prop.
loop 0.
loop N :- N > 0, mk 10 L, len L K, K = 10, M is N - 1, loop M.
type mk int -> list int -> prop.
mk 0 [] :- !.
mk N [N|T] :- N > 0, M is N - 1, mk M T.
type len list int -> int -> prop.
len [] 0.
len [_|T] K :- len T J, K is J + 1.
type pick int -> list int -> prop.
pick X [X|_].
pick X [_|T] :- pick X T."

/-- All solutions of `q` (printed) and the variable count of the last store, with compaction on
or off. -/
private partial def runAll (p : CompiledProgram) (q : String) (gc : Bool) :
    IO (List String × Nat) := do
  let prep ← match p.prepare q with
    | .ok prep => pure prep
    | .error e => fail s!"{e}"
  let env := p.env Id prep.syms
  let rec go (M : Machine Unit) (acc : List String) (nv : Nat) (fuel : Nat) : IO (List String × Nat) :=
    match fuel with
    | 0 => fail "too many solutions"
    | fuel + 1 =>
      match Id.run (runLoop env M) with
      | .yield sol M' => go M' (acc ++ [toString (mkSolution prep.syms prep.names sol)]) sol.store.nextVar fuel
      | .exhausted .. => pure (acc, nv)
      | .error e => fail s!"{e}"
      | _ => fail "out of fuel"
  let M := if gc then prep.machine else { prep.machine with gcBase := none }
  go M [] 0 100

-- @tg: verifies:: [[openspec:elpi-core-engine#Store compaction#A long deterministic run keeps its store small]]
#eval show IO Unit from do
  let p ← load loopProgram
  let (on, nvOn) ← runAll p "loop 100000" true
  let (off, nvOff) ← runAll p "loop 100000" false
  expectEq on off "the answers"
  check (nvOn < 1000000) s!"with compaction the store still holds {nvOn} variables"
  check (nvOff > 3000000) s!"without compaction the store holds only {nvOff} variables: the test no longer exercises it"

-- @tg: verifies:: [[openspec:elpi-core-engine#Store compaction#Compaction under a choice point keeps the answers]]
#eval show IO Unit from do
  let p ← load loopProgram
  let q := "pick X [1, 2, 3], loop 50000, X >= 2, mk 5 L"
  let (on, _) ← runAll p q true
  let (off, _) ← runAll p q false
  expectEq on.length 2 "two solutions"
  expectEq on off "the answers and their order"

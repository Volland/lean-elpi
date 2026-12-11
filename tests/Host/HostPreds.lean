import TestUtil
open Elpi TestUtil

/-! Host predicates in sliced runs (`Host.declareHost`, `Host.HostFn`, `Host.runSliceIO`): a
program calls a predicate answered by a Lean function in `IO`, and slices of any size give the
same solutions in the same order as one run. -/

private def hostLoad (src : String) : IO CompiledProgram :=
  match Host.loadUnits [("test", src)] with
  | .ok p => pure p
  | .error e => fail s!"program failed to load: {e}"

private def declared (p : CompiledProgram) (name sig : String) : IO CompiledProgram :=
  match Host.declareHost p name sig with
  | .ok p => pure p
  | .error e => fail s!"declareHost failed: {e}"

private def goalOf (p : CompiledProgram) (pred : String) (args : Array Host.GoalArg)
    (fuel : Nat := defaultFuel) : IO Host.Query :=
  match Host.buildGoal p pred args fuel with
  | .ok q => pure q
  | .error e => fail s!"goal failed to build: {e}"

/-- Every solution and how the search ended, in slices of `n` steps. -/
private partial def runAll (fn : Host.HostFn) (q : Host.Query) (n : Nat) :
    IO (Array (Array (String × Host.ResultTerm)) × String) :=
  go q #[]
where
  go (q : Host.Query) (acc : Array (Array (String × Host.ResultTerm))) :
      IO (Array (Array (String × Host.ResultTerm)) × String) := do
    match (← Host.runSliceIO fn q n).1 with
    | .solution bs _ q' => go q' (acc.push bs)
    | .paused q' => go q' acc
    | .exhausted => return (acc, "exhausted")
    | .error e => return (acc, s!"error: {e}")

/-- A stored relation the host answers: `edge A B` for the integers A of a chain, and an
`int` output. A call counts, to show that a host call is made once per use. -/
private def edgeFn (calls : IO.Ref Nat) : Host.HostFn := fun name args => do
  calls.modify (· + 1)
  match name, args with
  | "edge", #[.int a, _] =>
    if a < 12 then return .ok #[#[.int (a + 1)], #[.int (a + 2)]] else return .ok #[]
  | _, _ => return .error s!"unexpected call {name} {args}"

private def edgeProgram : String := "
pred edge i:int, o:int.
pred reach i:int, o:int.
reach X Y :- edge X Y.
reach X Z :- edge X Y, reach Y Z.
pred pairs o:int.
pairs N :- std.findall (reach 1 _) L, std.length L N."

-- @tg: verifies:: [[openspec:elpi-host-api#Host predicates in sliced runs#Slices equal one run with host predicates]]
#eval show IO Unit from do
  let p ← declared (← hostLoad edgeProgram) "edge" "pred edge i:int, o:int."
  let calls ← IO.mkRef 0
  let fn := edgeFn calls
  for (pred, args) in [("reach", #[Host.GoalArg.value (.int 1), .out "X"]), ("pairs", #[.out "N"])] do
    let (want, wantEnd) ← runAll fn (← goalOf p pred args) defaultFuel
    check (want.size > 0) s!"{pred} has solutions"
    expectEq wantEnd "exhausted" s!"{pred}: one run ends by exhaustion"
    for n in [1, 2, 7, 100, 4096] do
      let (got, gotEnd) ← runAll fn (← goalOf p pred args) n
      check (got == want) s!"{pred} in slices of {n}: same solutions in the same order"
      expectEq gotEnd wantEnd s!"{pred} in slices of {n}: same ending"
  check ((← calls.get) > 0) "the host function was called"

-- the first solutions are the ones the rows give, in row order
#eval show IO Unit from do
  let p ← declared (← hostLoad edgeProgram) "edge" "pred edge i:int, o:int."
  let calls ← IO.mkRef 0
  let (sols, _) ← runAll (edgeFn calls) (← goalOf p "edge" #[.value (.int 5), .out "Y"]) defaultFuel
  expectEq (sols.map fun s => s.map (·.2)).toList [#[Host.ResultTerm.int 6], #[.int 7]] "rows in order"
  let (empty, e) ← runAll (edgeFn calls) (← goalOf p "edge" #[.value (.int 12), .out "Y"]) defaultFuel
  check empty.isEmpty "no rows is failure"
  expectEq e "exhausted" "no rows ends by exhaustion"

-- an error from the host ends the run with that error, never with zero rows
#eval show IO Unit from do
  let p ← declared (← hostLoad edgeProgram) "edge" "pred edge i:int, o:int."
  let bad : Host.HostFn := fun _ _ => return .error "the store is unreadable"
  let (sols, e) ← runAll bad (← goalOf p "reach" #[.value (.int 1), .out "X"]) 3
  check sols.isEmpty "no solution before the error"
  check (hasSub e "the store is unreadable" && hasSub e "edge") s!"the error names the host and the predicate: {e}"
  -- a row of the wrong width is an error too
  let wide : Host.HostFn := fun _ _ => return .ok #[#[.int 1, .int 2]]
  let (_, e2) ← runAll wide (← goalOf p "edge" #[.value (.int 1), .out "Y"]) 1000
  check (hasSub e2 "expected 1") s!"a row of the wrong width is refused: {e2}"

-- host constants must be declared by the host signature
#eval show IO Unit from do
  let p ← declared (← hostLoad "") "colour" "kind shade type.\ntype red, green shade.\npred colour o:shade."
  let fn : Host.HostFn := fun _ _ => return .ok #[#[.const "green"], #[.const "red"]]
  let (sols, e) ← runAll fn (← goalOf p "colour" #[.out "C"]) 100
  expectEq e "exhausted" "constants run ends"
  expectEq (sols.map fun s => s.map (·.2)).toList [#[Host.ResultTerm.const "green"], #[.const "red"]] "constants answered"
  let ghost : Host.HostFn := fun _ _ => return .ok #[#[.const "blue"]]
  let (_, e2) ← runAll ghost (← goalOf p "colour" #[.out "C"]) 100
  check (hasSub e2 "unknown constant 'blue'") s!"an undeclared constant is refused: {e2}"

-- a program with no host predicate runs as `runSlice` does
#eval show IO Unit from do
  let p ← hostLoad "pred n o:int.\nn 1.\nn 2.\nn 3."
  let q ← goalOf p "n" #[.out "X"]
  let (viaIO, e1) ← runAll (fun _ _ => return .ok #[]) q 2
  let rec pure_ (q : Host.Query) (acc : Array (Array (String × Host.ResultTerm))) (fuel : Nat) :
      Array (Array (String × Host.ResultTerm)) :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      match Host.runSlice q 2 with
      | .solution bs _ q' => pure_ q' (acc.push bs) f
      | .paused q' => pure_ q' acc f
      | _ => acc
  check (viaIO == pure_ q #[] 100) "same solutions as runSlice"
  expectEq e1 "exhausted" "same ending"

-- declaring a host predicate that clashes with a defined one is refused
#eval show IO Unit from do
  let p ← hostLoad "pred r o:int.\nr 1."
  match Host.declareHost p "r" "pred r o:int." with
  | .ok _ => fail "a clash must be refused"
  | .error e => check (hasSub (toString e) "clashes") s!"clash is reported: {e}"

-- the fuel a run uses does not depend on the slice size
#eval show IO Unit from do
  let p ← declared (← hostLoad edgeProgram) "edge" "pred edge i:int, o:int."
  let calls ← IO.mkRef 0
  let fn := edgeFn calls
  let usedWith (n : Nat) : IO Nat := do
    let mut q ← goalOf p "reach" #[.value (.int 1), .out "X"]
    let mut used := 0
    repeat
      let (s, u) ← Host.runSliceIO fn q n
      used := used + u
      match s with
      | .solution _ _ q' => q := q'
      | .paused q' => q := q'
      | .exhausted | .error _ => break
    return used
  let want ← usedWith defaultFuel
  check (want > 0) "a run uses fuel"
  for n in [1, 64, 10000] do
    expectEq (← usedWith n) want s!"fuel used in slices of {n}"

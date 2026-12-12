import TestUtil
import Elpi.Host.LF
open Elpi TestUtil

/-! LF solves with host judgments (`Host.lfLoad`, `Host.lfSolveIO`): the proof term and the
host atoms it used. -/

private def reachSig : String := "#lf
id : type.
a : id.
b : id.
c : id.
link : id -> id -> type.
reach : id -> id -> type.
reach_step : reach X Y <- link X Y.
reach_trans : reach X Z <- link X Y <- reach Y Z.
"

/-- The stored facts: `link a b` and `link b c`. Rows agree with the arguments already bound. -/
private def linkFn (calls : IO.Ref (Array String)) : Host.LFHostFn := fun fam args => do
  calls.modify (·.push s!"{fam} {args}")
  let rows : Array (Array Host.ResultTerm) := #[#[.const "a", .const "b"], #[.const "b", .const "c"]]
  let agree (r : Array Host.ResultTerm) : Bool := (r.zip args).all fun (x, y) => y == .unbound || x == y
  return .ok (rows.filter agree)

-- @tg: verifies:: [[openspec:elpi-host-api#LF solves with host judgments#Proof with its leaves]]
#eval show IO Unit from do
  let lp ← match Host.lfLoad "reach" reachSig ["link"] with
    | .ok lp => pure lp
    | .error e => fail s!"the signature does not load: {e}"
  let calls ← IO.mkRef #[]
  match ← Host.lfSolveIO (linkFn calls) lp "reach a c" with
  | .error e => fail s!"solve: {e}"
  | .ok none => fail "reach a c has an answer"
  | .ok (some r) =>
    expectEq r.leaves.size 2 s!"the two link judgments are the leaves: {r.leaves}"
    let shown := r.leaves.toList.map toString
    check (shown.contains "(lf.leaf link [a, b])" && shown.contains "(lf.leaf link [b, c])") s!"leaves: {shown}"
    check (r.used > 0) "a solve uses fuel"
    check (hasSub (toString r.proof) "reach_trans") s!"the proof is built of reach_trans: {r.proof}"
  -- no answer: no link from c
  match ← Host.lfSolveIO (linkFn calls) lp "reach c a" with
  | .ok none => pure ()
  | _ => fail "reach c a has no answer"
  -- a host error ends the solve with that error
  let bad : Host.LFHostFn := fun _ _ => return .error "the store is unreadable"
  match ← Host.lfSolveIO bad lp "reach a c" with
  | .error e => check (hasSub (toString e) "the store is unreadable" && hasSub (toString e) "link") s!"error names the judgment: {e}"
  | _ => fail "a host error ends the solve"
  -- a host family with constants of its own is refused
  match Host.lfLoad "reach" reachSig ["reach"] with
  | .error _ => pure ()
  | .ok _ => fail "reach has constants of its own"

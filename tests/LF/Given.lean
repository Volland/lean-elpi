import TestUtil
import Lean
import Elpi.Host.LF
open Elpi TestUtil

/-! `#given`: a judgment family the caller defines. The export emits no inductive for it and applies
the caller's Lean function; the proof of a given atom is a leaf the caller supplies. -/

private def infos (msgs : List (Lean.MessageSeverity × Nat × Nat × String)) : List String :=
  msgs.filterMap fun (s, _, _, t) => if s == .information then some t else none

private def errors (msgs : List (Lean.MessageSeverity × Nat × Nat × String)) : List String :=
  msgs.filterMap fun (s, _, _, t) => if s == .error then some t else none

private def given (extra : String := "") : String :=
  "#lf\n#bridge nat = Nat.\nlink : nat -> nat -> type.\nreach : nat -> nat -> type.\n" ++
  "reach_step : reach X Y <- link X Y.\nreach_trans : reach X Z <- link X Y <- reach Y Z.\n" ++
  "#given link = Edb.\n" ++ extra

private def loadSig (src : String) : Except LF.LFError LF.LFSig := LF.loadSource "g" "<given>" src

-- @tg: verifies:: [[openspec:elpi-lf#Given judgment families]]
#eval show IO Unit from do
  match loadSig (given) with
  | .error e => fail s!"loads: {e}"
  | .ok sig => check (sig.given.toList == [("link", "Edb")]) s!"given: {sig.given.toList}"
  -- an unknown family and a syntax family are refused
  match loadSig "#lf\nnat : type.\n#given nope = Edb.\n" with
  | .error e => check (hasSub (toString e) "not a family") s!"{e}"
  | .ok _ => fail "an unknown family is refused"
  match loadSig "#lf\nnat : type.\nlink : nat -> type.\n#given nat = Edb.\n" with
  | .error e => check (hasSub (toString e) "syntax family") s!"{e}"
  | .ok _ => fail "a syntax family is refused"

-- @tg: verifies:: [[openspec:elpi-lf#Given judgment families]]
#eval show IO Unit from do
  let .ok sig := loadSig (given) | fail "loads"
  let .ok src := LF.exportSource sig | fail "exports"
  -- no inductive for the given family; the constructors apply the caller's function
  check (!hasSub src "inductive Link") s!"{src}"
  check (hasSub src "inductive Reach") s!"{src}"
  check (hasSub src "(@Edb «X» «Y»)") s!"{src}"
  -- the export does not depend on how the function is defined: it is a function of the signature
  let .ok src2 := LF.exportSource sig | fail "exports"
  expectEq src src2 "the export is stable"
  -- a constant of the given family is refused, naming it
  let .ok sig2 := loadSig (given "link_ax : link 1 2.\n") | fail "loads with a constant"
  match LF.exportSource sig2 with
  | .error e => check (hasSub (toString e) "link_ax" && hasSub (toString e) "given family") s!"{e}"
  | .ok _ => fail "a constant of a given family is refused"

/-- The stored facts `link 1 2` and `link 2 3`, answering the given family. -/
private def fn : Host.LFHostFn := fun _ args => do
  let rows : Array (Array Host.ResultTerm) := #[#[.int 1, .int 2], #[.int 2, .int 3]]
  return .ok (rows.filter fun r => (r.zip args).all fun (x, y) => y == .unbound || x == y)

-- @tg: verifies:: [[openspec:elpi-lf#Leaves of a derivation]]
#eval show IO Unit from do
  let lp ← match Host.lfLoad "g" (given) ["link"] with
    | .ok lp => pure lp
    | .error e => fail s!"loads: {e}"
  let some r ← (do match ← Host.lfSolveIO fn lp "reach 1 3" with
      | .ok r => pure r | .error e => fail s!"solve: {e}") | fail "reach 1 3 has an answer"
  let .ok cert := Host.lfCertify lp r | fail "certifies"
  -- the leaves are the two given atoms, in order of first use, once each
  expectEq cert.leaves.size 2 s!"{cert.leaves.map (·.src)}"
  check ((cert.leaves.map (·.src)).toList == ["(@Edb 2 3)", "(@Edb 1 2)"]) s!"{cert.leaves.map (·.src)}"
  check (hasSub cert.statement.src "G.Reach 1 3") s!"{cert.statement.src}"

-- @tg: verifies:: [[openspec:elpi-lf#Leaf proofs for given families]]
#eval show IO Unit from do
  let header := "import Elpi\nopen Elpi.LFCmd\n"
  let sig := given
  let run (leaf : String) : String :=
    "inductive Edb : Nat → Nat → Prop where\n  | e12 : Edb 1 2\n  | e23 : Edb 2 3\n" ++
    "lf_signature g lp%{\n" ++ sig ++ "}%\nlf_export g\n" ++
    "open Lean Elab Command Elpi.LF in\nrun_cmd do\n" ++
    "  let .ok sig := Elpi.LFCmd.getSig (← getEnv) \"g\" | throwError \"no sig\"\n" ++
    "  let lp ← match Elpi.Host.lfLoad \"g\" " ++ (repr sig).pretty ++ " [\"link\"] with | .ok lp => pure lp | .error e => throwError \"{e}\"\n" ++
    "  let rows : Array (Array Elpi.Host.ResultTerm) := #[#[.int 1, .int 2], #[.int 2, .int 3]]\n" ++
    "  let fn : Elpi.Host.LFHostFn := fun _ args => pure (.ok (rows.filter fun r => (r.zip args).all fun (x, y) => y == .unbound || x == y))\n" ++
    "  let .ok (some r) ← liftIO (Elpi.Host.lfSolveIO fn lp \"reach 1 3\") | throwError \"no answer\"\n" ++
    "  let leaf : Expr → Option Expr := fun e => " ++ leaf ++ "\n" ++
    "  try\n    liftCoreM (Elpi.LFCmd.certifyProof sig r.syms `reach13 r.fam r.goalArgs r.rawProof (recheck := false) (leaf := leaf))\n" ++
    "    logInfo \"CERTIFIED\"\n  catch e => logInfo m!\"REJECTED {e.toMessageData}\"\n" ++
    "#print axioms reach13\n"
  -- the caller's leaf proofs: `Edb.e12` and `Edb.e23`, matched on the atom's arguments
  let good := "match e.getAppArgs.map (·.rawNatLit?) with\n    | #[some 1, some 2] => some (mkConst `Edb.e12)\n    | #[some 2, some 3] => some (mkConst `Edb.e23)\n    | _ => none"
  let msgs ← elabSource (header ++ run good)
  let all := " ".intercalate (infos msgs)
  check ((errors msgs).isEmpty) s!"errors: {errors msgs}"
  check (hasSub all "CERTIFIED") s!"{all}"
  check (hasSub all "does not depend on any axioms") s!"{all}"
  -- no leaf: the certificate fails, naming the atom, and adds nothing
  let msgs2 ← elabSource (header ++ run "none")
  let all2 := " ".intercalate (infos msgs2)
  check (hasSub all2 "REJECTED" && hasSub all2 "Edb 2 3") s!"{all2}"
  check ((errors msgs2).any fun e => hasSub e "reach13") s!"reach13 must not exist: {errors msgs2}"
  -- a wrong leaf proof is rejected by the kernel
  let wrong := "some (mkConst `Edb.e12)"
  let msgs3 ← elabSource (header ++ run wrong)
  let all3 := " ".intercalate (infos msgs3)
  check (hasSub all3 "REJECTED") s!"{all3}"

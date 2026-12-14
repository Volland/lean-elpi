import Elpi.Host
import Elpi.LF.ProofTerm
import Elpi.LF.Export

/-!
# LF solves with host judgments

The LF layer through the host API: load an LF signature from source, mark some judgment
families as host judgments (their atoms are answered by a `HostFn`-like function, not by
constants of the signature), and solve a goal for its first answer with the proof term and
the host atoms the proof used (its leaves). A host atom's proof is the term
`lf.leaf fam [args]`, so the leaves of a derivation are exactly the `lf.leaf` subterms of its
proof term, in the order they occur in it, each once.

A proof term with binders (a `pi` premise) comes back with `ResultTerm.lam` in the place of
each λ, as every `ResultTerm` does; the proofs of signatures without binders are exact.
-/

-- @lat: [[components#Host API]]

namespace Elpi.Host

open Elpi.LF

/-- A host judgment's implementation: the family name and the index arguments as the engine
sees them (an argument not yet bound is `.unbound`), to the rows of index arguments that hold,
or an error message. -/
abbrev LFHostFn := String → Array ResultTerm → IO (Except String (Array (Array ResultTerm)))

/-- A loaded LF signature, ready to solve goals. -/
structure LFProgram where
  sig : LFSig
  prog : CompiledProgram
  /-- The families answered by the host, with the number of their index arguments. -/
  host : List (String × Nat)

/-- The number of index arguments of a family of this kind. -/
def lfKindArity : LFKind → Nat
  | .type => 0
  | .pi _ _ c => 1 + lfKindArity c

/-- Load an LF signature (an `#lf` source) and declare the host judgments `hostFams`: judgment
families with no constants, whose atoms the `LFHostFn` answers. -/
-- @tg: implements:: [[openspec:elpi-host-api#LF solves with host judgments]]
def lfLoad (name src : String) (hostFams : List String := []) : Except Error LFProgram := do
  let sig ← (loadSource name "<lf>" src).mapError fun e => Error.engine (.load (toString e))
  let mut prog ← (elaborate sig).mapError fun m => Error.engine (.load m)
  let mut host : List (String × Nat) := []
  for fam in hostFams do
    let some (kind, role) := sig.families[fam]?
      | throw (.engine (.load s!"{fam} is not a family of the signature"))
    unless role == .judgment do throw (.engine (.load s!"{fam} is not a judgment family"))
    if sig.consts.toList.any fun (_, t) => t.target == some fam then
      throw (.engine (.load s!"the host judgment {fam} has constants of its own"))
    let n := lfKindArity kind
    let leafTy := if host.isEmpty then "type lf.leaf any -> any -> any.\n" else ""
    let args := ", ".intercalate (List.replicate (n + 1) "o:any")
    prog ← prog.declareHost (lfPredName fam) (leafTy ++ s!"pred {lfPredName fam} {args}.") |>.mapError .engine
    host := host ++ [(fam, n)]
  return { sig, prog, host }

/-- The first answer of an LF solve. -/
structure LFResult where
  /-- The proof term. -/
  proof : ResultTerm
  /-- The host atoms the proof used, as `lf.leaf fam [args]`, in the order they occur in the proof term. -/
  leaves : Array ResultTerm
  /-- The goal's variables and what they are bound to. -/
  bindings : Array (String × ResultTerm)
  /-- The fuel used, which counts as in any run: a host judgment is one step. -/
  used : Nat
  /-- The goal's family and its instantiated index arguments, and the proof as engine terms
  (what `lfCertify` translates). -/
  fam : String := ""
  goalArgs : Array Term := #[]
  rawProof : Term := default
  syms : Symbols := Symbols.initial

/-- The `Builtin IO` of a host judgment: rows from the function, each wrapped with its leaf
proof. -/
private def lfHostBuiltin (fn : LFHostFn) (fam : String) (n : Nat) (sig : BuiltinSig) : Builtin IO :=
  { sig
    run := fun c args => do
      let given := (args.extract 1 args.size).map fun a => ResultTerm.ofTerm c.syms (c.store.zonk a c.depth)
      match ← fn fam given with
      | .error msg => return .error s!"host judgment '{fam}': {msg}"
      | .ok rows =>
        let mut full : Array (Array Term) := #[]
        for r in rows do
          unless r.size == n do
            return .error s!"host judgment '{fam}': a row has {r.size} arguments, expected {n}"
          let leaf : ResultTerm := .app "lf.leaf" #[.const fam, .list r]
          match (#[leaf] ++ r).mapM (ResultTerm.toTermIn c.syms) with
          | .error msg => return .error s!"host judgment '{fam}': {msg}"
          | .ok ts => full := full.push ts
        if full.isEmpty then return .fail
        return .alts c.store (LazyList.ofList full.toList) }

/-- The `lf.leaf` subterms of a proof, in the order they occur, without repeats. -/
private partial def leavesOf (leaf : ConstId) : Term → Array Term → Array Term
  | .app (.const c) args, acc =>
    if c == leaf then (if acc.contains (.app (.const c) args) then acc else acc.push (.app (.const c) args))
    else args.foldl (fun acc a => leavesOf leaf a acc) acc
  | .app h args, acc => args.foldl (fun acc a => leavesOf leaf a acc) (leavesOf leaf h acc)
  | .lam b, acc => leavesOf leaf b acc
  | _, acc => acc

/-- Solve an LF goal (`of (lam …) T`, as in `#lf_query`) for its first answer within `fuel`
steps, under the signature's search strategy. `none` means there is no answer. A host
judgment's error ends the solve with that error. -/
-- @tg: implements:: [[openspec:elpi-host-api#LF solves with host judgments]]
partial def lfSolveIO (fn : LFHostFn) (lp : LFProgram) (goal : String) (fuel : Nat := defaultFuel) :
    IO (Except Error (Option LFResult)) := do
  match prepareQuery lp.sig lp.prog goal fuel with
  | .error m => return .error (.engine (.load m))
  | .ok (prep, fam, tmpl) =>
    let lfp : Std.HashSet Nat := lp.sig.families.fold (init := {}) fun s n _ => s.insert (lfPred n).idx
    let base := lp.prog.env IO prep.syms
    let builtins := lp.prog.hostPreds.foldl (init := base.builtins) fun m sig =>
      match lp.host.find? (fun (f, _) => lfPredName f == sig.name), prep.syms.find? sig.name with
      | some (f, n), some c => m.insert c.idx (lfHostBuiltin fn f n sig)
      | _, _ => m
    let judg := lp.sig.judgmentConsts
    let st0 := match lp.sig.strategy with | some d => Strategy.ofDirective d | none => dfs
    let leaf? := prep.syms.find? "lf.leaf"
    let rec go (strategy : Strategy) (M0 : Machine Unit) : IO (Except Error (Option LFResult)) := do
      let env := { base with builtins, lfPreds := lfp, bound := strategy.bound }
      let rec loop (M : Machine Unit) : IO (Except Error (Option LFResult)) := do
        match ← runLoop env M with
        | .yield sol M' =>
          let st := sol.store
          let vars := prep.names.map fun (_, u) => Term.uvar u #[]
          let proof := st.zonk vars[0]! 0
          if strategy.admits (proofHeight judg proof) then
            let leaves := match leaf? with | some l => leavesOf l proof #[] | none => #[]
            return .ok (some
              { proof := ResultTerm.ofTerm prep.syms proof
                leaves := leaves.map (ResultTerm.ofTerm prep.syms)
                bindings := (prep.names.toList.drop 1).toArray.map fun (n, u) =>
                  (n, ResultTerm.ofTerm prep.syms (st.zonk (.uvar u #[]) 0))
                used := fuel - M'.totalFuel
                fam := fam
                goalArgs := (tmpl.map (Term.renameCVars vars 0)).map (st.zonk · 0)
                rawProof := proof
                syms := prep.syms })
          else loop M'
        | .exhausted cutoff left _ =>
          match strategy.next? cutoff with
          | some s' => go s' { M0 with fuel := left, reserve := 0 }
          | none => return .ok none
        | .outOfFuel | .paused _ => return .error (.engine .outOfFuel)
        | .error e => return .error (.engine e)
      loop M0
    go st0 prep.machine

/-! ### Exporting and certifying a solve

The Lean export of a signature and the certificate of an answer, through the host API. A `#given`
family is the caller's Lean function: its atoms are leaves of the proof, and `lfCertify` asks
the caller (through `LExp.leaf`) for each leaf's proof, which the caller supplies when it builds the
Lean term. -/

/-- The Lean source of the signature: one inductive per syntax family and per judgment family
that is not `#given`, and one constructor per constant. Independent of how a given function is
defined. -/
-- @tg: implements:: [[openspec:elpi-host-api#LF export and certificates through the host API]]
def lfExportSource (lp : LFProgram) : Except Error String :=
  (exportSource lp.sig).mapError fun e => .engine (.load (toString e))

/-- A certificate of an answer: the statement and the proof as explicit constructor
applications, and the atoms of `#given` families the proof relies on (its leaves), in order of
first use without repeats. -/
structure LFCertificate where
  statement : LExp
  proof : LExp
  leaves : Array LExp

-- @tg: implements:: [[openspec:elpi-host-api#LF export and certificates through the host API]]
def lfCertify (lp : LFProgram) (r : LFResult) : Except Error LFCertificate := do
  let (st, pr) ← (certificate lp.sig r.syms r.fam r.goalArgs r.rawProof (recheck := false)).mapError
    fun e => .engine (.load e.msg)
  return { statement := st, proof := pr, leaves := pr.leaves #[] }

end Elpi.Host

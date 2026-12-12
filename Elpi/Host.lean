import Elpi.Runtime.Api
import Elpi.Host.Types
import Elpi.Host.Ast
import Elpi.Host.Print

/-!
# Host API

The stable surface for programs that embed LeanElpi as a library: look up a predicate's
signature, compile named source units, build goals from terms, run them in resumable fuel
slices that return structured terms, add ground facts as terms, and read a program's clauses
as a public AST. A host imports only `Elpi.Host`; the engine modules behind it may change.
-/

-- @lat: [[components#Host API]]

namespace Elpi.Host

/-! ### Signatures -/

/-- An internal type as a `TyTerm`; quantified variables take their declared names. -/
partial def TyTerm.ofTy (names : Array String) : Ty → TyTerm
  | .con n [] => .const n
  | .con n as => .app n (as.map (ofTy names))
  | .arrow a b => .arrow (ofTy names a) (ofTy names b)
  | .gen i => .var (names[i]?.getD s!"'{i}")
  | .mv i => .var s!"?{i}"

/-- The argument types of a predicate type `t1 -> … -> tn -> prop`, or `none` if `ty` does not
end in `prop`. -/
partial def predArgTys (ty : Ty) : Option (List Ty) :=
  match ty with
  | .con "prop" [] => some []
  | .arrow a b => (predArgTys b).map (a :: ·)
  | _ => none

/-- The declared signature of `name`, or `none` when no `pred` or `type … -> prop` declares it.
Arguments of a `type` declaration have mode `o`, as the loader defaults them. -/
-- @tg: implements:: [[openspec:elpi-host-api#Predicate signature lookup]]
def predSig? (p : CompiledProgram) (name : String) : Option PredSig := do
  let sc ← p.sig.consts[name]?
  let tys ← predArgTys sc.ty
  let modes := p.sig.modes.getD name #[]
  let args := tys.toArray.mapIdx fun i t =>
    { mode := modes[i]?.getD .o, ty := TyTerm.ofTy sc.varNames t : Arg }
  return { name, args }

/-- Words a host must not use as generated identifiers: the parser's keywords and the kinds,
constants and predicates the prelude and standard library declare. -/
def reservedNames : Std.HashSet String :=
  let keywords := ["accumulate", "after", "before", "chr", "constraint", "external", "i",
    "index", "kind", "macro", "mode", "name", "namespace", "o", "pred", "rule", "shorten",
    "type", "typeabbrev", "pi", "sigma", "is", "mod", "div", "not", "true", "fail"]
  let base := match baseProgram with
    | .ok p => p.sig.kinds.toList.map (·.1) ++ p.sig.consts.toList.map (·.1)
    | .error _ => []
  (keywords ++ base ++ (Builtins.core Id).map (·.sig.name)).foldl (init := {}) (·.insert ·)

/-! ### Loading -/

/-- Resolve an accumulated name against the host libraries first, then the embedded ones. -/
private def libraryFind (libs : List (String × String)) (name : String) (_from : String) :
    Id (Option (String × String)) :=
  match libs.find? (·.1 == name) with
  | some lib => some lib
  | none => (Std.embedded.find? (·.1 == name)).map fun (n, t) => (n, t)

/-- Parse the units in order, resolving `accumulate` against the host libraries `libs` (name ↦
source) and then the embedded libraries. -/
def parseUnits (units : List (String × String)) (libs : List (String × String) := []) :
    Except Error (List Decl) := do
  let mut out : List Decl := []
  for (name, src) in units do
    match Id.run (Elpi.loadUnits (libraryFind libs) name src) with
    | .ok ds => out := out ++ ds
    | .error e => throw (.located [Diagnostic.ofPos e.pos e.msg])
  return out

/-- The names a unit accumulates, in order, without resolving them. -/
def accumulates (name src : String) : Except Error (List String) :=
  match Parser.parseProgram name src with
  | .ok raw => .ok (Ast.accumulatesOf raw)
  | .error e => .error (.located [Diagnostic.ofPos e.pos e.msg])

/-- Compile an ordered list of named source units, such as a generated signature followed by a
module, as one program. `accumulate` directives resolve against the host libraries `libs`, such
as modules stored by the host, and then the embedded libraries; each library loads at most once
per unit. Parse and type errors are located in the unit or library they come from. -/
-- @tg: implements:: [[openspec:elpi-host-api#Multi-unit load keeps positions]]
-- @tg: implements:: [[openspec:elpi-host-api#Host libraries for accumulate]]
def loadUnits (units : List (String × String)) (libs : List (String × String) := []) :
    Except Error CompiledProgram := do
  let base ← baseProgram |>.mapError .engine
  let ds ← parseUnits units libs
  match base.addDeclsAt ds with
  | .ok p => return p
  | .error (.type es) => throw (.located (es.map fun e => Diagnostic.ofPos e.pos e.msg))
  | .error (.other e) => throw (.engine e)

/-! ### Clause AST -/

/-- The public clause AST of the units. They are compiled first, so the view is of a program
that parses and type-checks. `view` picks the units and host libraries the view shows, by name
(a host leaves out a generated signature this way); embedded libraries are always left out. -/
-- @tg: implements:: [[openspec:elpi-host-api#Public clause AST]]
def ast (units : List (String × String)) (libs : List (String × String) := [])
    (view : String → Bool := fun _ => true) : Except Error Ast.Program := do
  let p ← loadUnits units libs
  let defined := p.definedNames
  let builtins : Std.HashSet String :=
    ((Builtins.core Id).map (·.sig.name) ++ p.extra.map (·.sig.name)).foldl (init := {})
      fun s n => if defined.contains n then s else s.insert n
  let shown (file : String) : Bool :=
    (units.any (·.1 == file) || libs.any (·.1 == file)) && view file
  let mut prog : Ast.Program := {}
  for (name, src) in units ++ libs do
    if shown name then
      match Parser.parseProgram name src with
      | .ok raw => prog := { prog with accumulates := prog.accumulates ++ (Ast.accumulatesOf raw).toArray }
      | .error e => throw (.located [Diagnostic.ofPos e.pos e.msg])
  for d in ← parseUnits units libs do
    match d with
    | .kind names ty pos =>
      if shown pos.file then
        prog := { prog with kinds := prog.kinds ++ (names.map (·, Typecheck.kindArity ty)).toArray }
    | .type names _ pos =>
      if shown pos.file then
        for n in names do
          if let some sc := p.sig.consts[n]? then
            prog := { prog with types := prog.types.push (n, TyTerm.ofTy sc.varNames sc.ty) }
    | .pred name _ pos _ =>
      if shown pos.file then
        if let some ps := predSig? p name then prog := { prog with preds := prog.preds.push ps }
    | .clause attrs t pos =>
      if shown pos.file then
        if let some c := Ast.clauseOf builtins attrs (elimSpilling t) pos then
          prog := { prog with clauses := prog.clauses.push c }
    | _ => pure ()
  return prog

/-! ### Parsing without compiling -/

/-- The predicates the parse-only view classifies as builtins: the engine's native predicates,
except those the prelude or `defined` define by clauses. -/
private def parseBuiltins (defined : Std.HashSet String) : Std.HashSet String :=
  let base := match baseProgram with
    | .ok p => p.definedNames
    | .error _ => {}
  (Builtins.core Id).foldl (init := {}) fun s b =>
    let n := b.sig.name
    if base.contains n || defined.contains n then s else s.insert n

/-- The public clause AST of the units, parsed but neither compiled nor type-checked, with every
construct the view does not represent (`Ast.Unsupported.kinds`), in source order per unit.
`accumulate` is not resolved; clauses inside a `namespace` are in the view with qualified names.
Builtin calls are told apart by the engine's native predicates (not by builtins a Lean host
registers), as `ast` would without them. `kinds`, `types`, `preds` and `accumulates` stay empty:
those declarations are reported as unsupported. For a program whose unsupported list is empty,
`parseAst [(u, p.print)]` gives the same view back. Syntax errors are located as in `loadUnits`. -/
-- @tg: implements:: [[openspec:elpi-host-api#Parse-only clause AST]]
def parseAst (units : List (String × String)) :
    Except Error (Ast.Program × List Ast.Unsupported) := do
  let mut parsed : Array (List Decl × List Ast.Unsupported) := #[]
  for (name, src) in units do
    let located (e : ParseError) : Error := .located [Diagnostic.ofPos e.pos e.msg]
    let ds ← (Parser.parseProgram name src).mapError located
    let toks ← (Parser.lex name src).mapError located
    let us := (Ast.tokensUnsupported toks ++ Ast.declsUnsupported ds).mergeSort
      fun a b => a.pos.line < b.pos.line || (a.pos.line == b.pos.line && a.pos.col ≤ b.pos.col)
    parsed := parsed.push (ds, us)
  let flat := parsed.toList.flatMap fun (ds, _) => flattenNs [] ds
  let defined := flat.foldl (init := ({} : Std.HashSet String)) fun s d =>
    match d with
    | .clause attrs t pos =>
      match Ast.clauseOf {} attrs t pos with
      | some c => s.insert c.pred
      | none => s
    | _ => s
  let builtins := parseBuiltins defined
  let clauses := flat.filterMap fun d =>
    match d with
    | .clause attrs t pos => Ast.clauseOf builtins attrs (elimSpilling t) pos
    | _ => none
  return ({ clauses := clauses.toArray }, parsed.toList.flatMap (·.2))

/-- The goal of a query text as the public AST, parsed but not type-checked, with what the view
does not represent (spills, `pi` over hypothetical clauses, Lean quotations). A leading `?-` and
a trailing `.` are allowed. Builtins are the engine's native predicates. Syntax errors are
located in unit `<goal>`. `parseGoalAst g.print` gives `g` back. -/
-- @tg: implements:: [[openspec:elpi-host-api#Parse-only clause AST]]
def parseGoalAst (text : String) : Except Error (Ast.Goal × List Ast.Unsupported) := do
  let cs := text.toList
  let blank := cs.takeWhile Char.isWhitespace
  let text := match cs.drop blank.length with
    | '?' :: '-' :: rest => String.ofList (blank ++ ' ' :: ' ' :: rest)
    | _ => text
  let located (e : ParseError) : Error := .located [Diagnostic.ofPos e.pos e.msg]
  let t ← (Parser.parseQuery "<goal>" text).mapError located
  let toks ← (Parser.lex "<goal>" text).mapError located
  let us := (toks.toList.filterMap fun k => match k.tok with
      | .quote _ => some ({ kind := "lean-quote", pos := k.pos } : Ast.Unsupported)
      | _ => none) ++
    (Ast.spillsOf t).map ({ kind := "spill", pos := · }) ++
    (Ast.hypPisOfGoal t).map ({ kind := "hypothetical-pi", pos := · })
  let us := us.mergeSort
    fun a b => a.pos.line < b.pos.line || (a.pos.line == b.pos.line && a.pos.col ≤ b.pos.col)
  return (Ast.goalOf (parseBuiltins {}) (elimGoal t 0).1, us)

/-! ### Goals built from terms -/

/-- A query ready to run: its environment, the symbols it was built with, its output variables
and the machine, which `runSlice` consumes and hands back. -/
structure Query where
  env : Env Id
  syms : Symbols
  names : Array (String × UVarId)
  machine : Machine Unit
  /-- The environment of runs that may do IO, which is what `runSliceIO` extends with the
  program's host predicates. -/
  ioEnv : Env IO
  /-- The host predicates the program declared with `declareHost`. -/
  hostPreds : List BuiltinSig := []

/-- A goal argument as surface syntax that never passes through the parser. -/
partial def ResultTerm.toSTm (pos : Pos) : ResultTerm → Except String STm
  | .const n => .ok (.const n pos)
  | .app h args => do
    if args.isEmpty then return .const h pos
    return .app (.const h pos) (← args.toList.mapM (toSTm pos)) pos
  | .int i => .ok (.int i pos)
  | .float b => .ok (.float (Float.ofBits b) pos)
  | .str s => .ok (.str s pos)
  | .list xs => do
    let items ← xs.toList.mapM (toSTm pos)
    return items.foldr (fun x acc => .app (.const "::" pos) [x, acc] pos) (.const "[]" pos)
  | .unbound => .error "an unbound variable is not an input value (use an output argument)"
  | .lam => .error "a λ-abstraction cannot be passed as a value"
  | .opaque t _ => .error s!"opaque host data ({t}) cannot be passed as a value"

/-- Build the goal `pred a1 … an` from terms. Values are handed to the engine as terms, never
printed and parsed; outputs become fresh variables. The goal is type-checked against the
predicate's signature, and a mismatch names the argument. -/
-- @tg: implements:: [[openspec:elpi-host-api#Goals built from terms]]
def buildGoal (p : CompiledProgram) (pred : String) (args : Array GoalArg)
    (fuel : Nat := defaultFuel) : Except Error Query := do
  let some sig := predSig? p pred | throw (.unknownPred pred)
  if sig.args.size != args.size then
    throw (.argument pred 0 s!"{pred} takes {sig.args.size} arguments, {args.size} given")
  -- each argument carries its (1-based) position as its column, so a type error names it
  let mut stms : Array STm := #[]
  for h : i in [0:args.size] do
    let pos : Pos := { file := "<goal>", line := 1, col := i + 1 }
    match args[i] with
    | .value v =>
      match v.toSTm pos with
      | .ok t => stms := stms.push t
      | .error m => throw (.argument pred (i + 1) m)
    | .out n =>
      if n.isEmpty || n.startsWith "_" then
        throw (.argument pred (i + 1) s!"output variable name '{n}' must not be empty or start with '_'")
      stms := stms.push (.var n pos)
  let p0 : Pos := { file := "<goal>", line := 1, col := 0 }
  let goal := if stms.isEmpty then STm.const pred p0 else .app (.const pred p0) stms.toList p0
  match Typecheck.checkProgram p.sig [] (some goal) p.definedNames p.typed with
  | .error (e :: _) =>
    throw (.argument pred (if e.pos.file == "<goal>" then e.pos.col else 0) e.msg)
  | .error [] => throw (.argument pred 0 "ill-typed goal")
  | .ok _ => pure ()
  let prep ← p.prepareTm goal fuel |>.mapError .engine
  return { env := p.env Id prep.syms, syms := prep.syms, names := prep.names, machine := prep.machine,
           ioEnv := p.env IO prep.syms, hostPreds := p.hostPreds }

/-- Parse a goal written as text, such as a debug query typed by a user, against the program.
Its named variables (not `_` or `_X`) are the outputs. Parse and type errors are located in unit
`<goal>`, with the column inside the goal text. Use `buildGoal` for goals built from values. -/
-- @tg: implements:: [[openspec:elpi-host-api#Goals parsed from text]]
def parseGoal (p : CompiledProgram) (text : String) (fuel : Nat := defaultFuel) :
    Except Error Query := do
  let t ← match Parser.parseQuery "<goal>" text with
    | .ok t => pure t
    | .error e => throw (.located [Diagnostic.ofPos e.pos e.msg])
  match Typecheck.checkProgram p.sig [] (some t) p.definedNames p.typed with
  | .error es => throw (.located (es.map fun e => Diagnostic.ofPos e.pos e.msg))
  | .ok _ => pure ()
  let prep ← p.prepareTm t fuel |>.mapError .engine
  return { env := p.env Id prep.syms, syms := prep.syms, names := prep.names, machine := prep.machine,
           ioEnv := p.env IO prep.syms, hostPreds := p.hostPreds }

/-! ### Structured solutions and fuel slices -/

/-- Collect the items of a proper list `x :: xs` (after the first item); `none` if its tail is
not `[]`. -/
partial def listItems (t : Term) (acc : Array Term) : Option (Array Term) :=
  match t with
  | .const c => if c == cNil then some acc else none
  | .app (.const c) #[x, xs] => if c == cCons then listItems xs (acc.push x) else none
  | _ => none

/-- A fully dereferenced term as a `ResultTerm`. -/
-- @tg: implements:: [[openspec:elpi-host-api#Structured solution terms]]
partial def ResultTerm.ofTerm (syms : Symbols) : Term → ResultTerm
  | .const c => if c == cNil then .list #[] else .const (syms.name c)
  | .app (.const c) args =>
    if c == cCons && args.size == 2 then
      match listItems args[1]! #[args[0]!] with
      | some xs => .list (xs.map (ofTerm syms))
      | none => .app "::" (args.map (ofTerm syms))
    else .app (syms.name c) (args.map (ofTerm syms))
  | .app _ _ | .bound _ => .opaque "bound" ""
  | .lit (.int i) => .int i
  | .lit (.float f) => .ofFloat f
  | .lit (.str s) => .str s
  | .uvar .. | .cvar .. => .unbound
  | .lam _ => .lam
  | .builtinData d => .opaque d.typeName d.data

/-- The outcome of one fuel slice. -/
inductive Slice where
  /-- A solution: the output variables in order, the suspended constraints, and the query that
  continues the search after it. -/
  | solution (bindings : Array (String × ResultTerm)) (constraints : List String) (resume : Query)
  | exhausted
  /-- The slice's fuel ran out; `resume` continues the same search. -/
  | paused (resume : Query)
  | error (e : ElpiError)

/-- Hand the slice's leftover fuel back to the budget. -/
@[inline] private def unslice (M : Machine Unit) : Machine Unit :=
  { M with fuel := M.totalFuel, reserve := 0 }

/-- The slice a run's outcome stands for: the query that resumes it keeps the machine the run
handed back, with the slice's leftover fuel returned to the budget. It takes the parts of the
query, not the query, so that the caller holds no second reference to the machine while it runs
(the store is then updated in place). -/
private def sliceOf (env : Env Id) (syms : Symbols) (names : Array (String × UVarId))
    (ioEnv : Env IO) (hostPreds : List BuiltinSig) : Step Unit → Slice
  | .yield sol M' =>
    let bindings := names.map fun (nm, u) => (nm, ResultTerm.ofTerm syms (sol.store.zonk (.uvar u #[]) 0))
    let cs := if sol.constraints.isEmpty then [] else (mkSolution syms names sol).constraintLines
    .solution bindings cs ⟨env, syms, names, unslice M', ioEnv, hostPreds⟩
  | .paused M' => .paused ⟨env, syms, names, unslice M', ioEnv, hostPreds⟩
  | .exhausted .. => .exhausted
  | .outOfFuel => .error .outOfFuel
  | .error e => .error e

/-- The fuel a slice used, out of the `f` steps it was granted from the `total` the query had
(an exhausted search reports the total fuel it has left). -/
private def usedOf (total f : Nat) : Step Unit → Nat
  | .yield _ M' => f - M'.fuel
  | .exhausted _ left _ => total - left
  | .paused _ | .outOfFuel | .error _ => f

/-- Run at most `n` resolution steps of the query, out of its remaining budget. Slices of any
size give the same solutions in the same order as one run with the whole budget; running out
of the budget itself is `error outOfFuel`. A nested `findall` finishes inside the slice that
starts it, so that slice may run longer than `n`.

Pass the query on without keeping another reference to it, so the store stays uniquely owned
and is updated in place. -/
-- @tg: implements:: [[openspec:elpi-host-api#Resumable fuel slices]]
def runSlice (q : Query) (n : Nat) : Slice :=
  let ⟨env, syms, names, M, ioEnv, hostPreds⟩ := q
  let total := M.totalFuel
  let f := min n total
  sliceOf env syms names ioEnv hostPreds (Id.run (runLoop env { M with fuel := f, reserve := total - f }))

/-! ### Host predicates in sliced runs -/

/-- Declare the host predicate `name` on a program: its signature (`sigSrc`, which may also
declare the kinds and types it mentions) is type-checked into the program, and a call to it is
answered by the `HostFn` that `runSliceIO` is given. The program may already declare `name`
(so its clauses can call it) but must not define clauses for it, and `name` must not be an
existing predicate or builtin. -/
-- @tg: implements:: [[openspec:elpi-host-api#Host predicates in sliced runs]]
def declareHost (p : CompiledProgram) (name sigSrc : String) : Except Error CompiledProgram :=
  p.declareHost name sigSrc |>.mapError .engine

/-- A host predicate's implementation: the predicate's name and all its arguments, as the
engine sees them when the call is made (an output argument not yet bound is `.unbound`), to
the rows it answers, each holding one value per output argument in order (mode `o`), or an
error message. No row means the call fails; an error ends the run with
`ElpiError` naming the predicate. A `HostFn` must be a function of its arguments and of state
that does not change during the run: a slice size then changes neither answers nor order. -/
abbrev HostFn := String → Array ResultTerm → IO (Except String (Array (Array ResultTerm)))

/-- A host answer as an engine term when the symbols are fixed, as during a run: a constant
must be known to the program, and every constant a host signature declares is. -/
partial def ResultTerm.toTermIn (syms : Symbols) : ResultTerm → Except String Term
  | .const n => match syms.find? n with
    | some c => .ok (.const c)
    | none => .error s!"unknown constant '{n}'"
  | .app h args => do
    let some c := syms.find? h | throw s!"unknown constant '{h}'"
    return Term.mkApp (.const c) (← args.mapM (toTermIn syms))
  | .int i => encodeInt i
  | .float b => .ok (.lit (.float (Float.ofBits b)))
  | .str s => .ok (.lit (.str s))
  | .list xs => do
    let items ← xs.mapM (toTermIn syms)
    return items.foldr (fun x acc => Term.mkApp (.const cCons) #[x, acc]) (.const cNil)
  | .unbound => .error "an unbound variable is not a host value"
  | .lam => .error "a λ-abstraction is not a host value"
  | .opaque t _ => .error s!"opaque host data ({t}) is not a host value"

/-- The `Builtin IO` that answers the host predicate `sig` through `fn`. -/
private def hostBuiltin (fn : HostFn) (sig : BuiltinSig) : Builtin IO :=
  { sig
    run := fun c args => do
      let isOut (i : Nat) := sig.modes.getD i Mode.o == Mode.o
      let nOut := (List.range args.size).countP isOut
      let given := args.map fun a => ResultTerm.ofTerm c.syms (c.store.zonk a c.depth)
      match ← fn sig.name given with
      | .error msg => return .error s!"host predicate '{sig.name}': {msg}"
      | .ok rows =>
        let mut full : Array (Array Term) := #[]
        for r in rows do
          unless r.size == nOut do
            return .error s!"host predicate '{sig.name}': a row has {r.size} values, expected {nOut} (one per output argument)"
          match r.mapM (ResultTerm.toTermIn c.syms) with
          | .error msg => return .error s!"host predicate '{sig.name}': {msg}"
          | .ok outs =>
            let mut k := 0
            let mut row : Array Term := #[]
            for i in [0:args.size] do
              if isOut i then
                row := row.push outs[k]!
                k := k + 1
              else row := row.push args[i]!
            full := full.push row
        if full.isEmpty then return .fail
        return .alts c.store (LazyList.ofList full.toList) }

/-- `runSlice` for a program with host predicates: run at most `n` resolution steps of the
query, answering a call to a declared host predicate with `fn`. A call to a host predicate is
one resolution step, whatever `fn` does. Slices of any size give the same solutions in the
same order as one run with the whole budget, provided `fn` is a function of its arguments
(see `HostFn`). A query of a program that declared no host predicate gives what `runSlice`
gives. The slice's fuel used comes with it: all of `n` (or what was left) when the slice
paused, the steps up to the solution or to the end of the search otherwise; the fuel used by
all the slices of a run is the same for any slice size. -/
-- @tg: implements:: [[openspec:elpi-host-api#Host predicates in sliced runs]]
def runSliceIO (fn : HostFn) (q : Query) (n : Nat) : IO (Slice × Nat) := do
  let ⟨env, syms, names, M, ioEnv, hostPreds⟩ := q
  let total := M.totalFuel
  let f := min n total
  let builtins := hostPreds.foldl (init := ioEnv.builtins) fun m sig =>
    match syms.find? sig.name with
    | some c => m.insert c.idx (hostBuiltin fn sig)
    | none => m
  let r ← runLoop { ioEnv with builtins } { M with fuel := f, reserve := total - f }
  return (sliceOf env syms names ioEnv hostPreds r, usedOf total f r)

/-- Every solution of a query, running it in slices of `n` steps; stops at the first error. -/
partial def solveSliced (q : Query) (n : Nat) (limit : Nat := 1000000) :
    Except ElpiError (Array (Array (String × ResultTerm))) :=
  go q #[]
where
  go (q : Query) (acc : Array (Array (String × ResultTerm))) :
      Except ElpiError (Array (Array (String × ResultTerm))) :=
    if acc.size ≥ limit then .ok acc else
    match runSlice q n with
    | .solution bs _ q' => go q' (acc.push bs)
    | .paused q' => go q' acc
    | .exhausted => .ok acc
    | .error e => .error e

/-- `solveSliced` with host predicates: every solution of a query, in slices of `n` steps, host
predicates answered by `fn`; stops at the first error. -/
partial def solveSlicedIO (fn : HostFn) (q : Query) (n : Nat) (limit : Nat := 1000000) :
    IO (Except ElpiError (Array (Array (String × ResultTerm)))) :=
  go q #[]
where
  go (q : Query) (acc : Array (Array (String × ResultTerm))) :
      IO (Except ElpiError (Array (Array (String × ResultTerm)))) := do
    if acc.size ≥ limit then return .ok acc
    match (← runSliceIO fn q n).1 with
    | .solution bs _ q' => go q' (acc.push bs)
    | .paused q' => go q' acc
    | .exhausted => return .ok acc
    | .error e => return .error e

/-! ### Bulk facts -/

/-- Substitution of the checker's type variables (`mv i`). -/
structure TySub where
  vars : Array (Option Ty) := #[]

def TySub.fresh (s : TySub) : Ty × TySub := (.mv s.vars.size, { vars := s.vars.push none })

def TySub.bind (s : TySub) (i : Nat) (t : Ty) : TySub := { vars := s.vars.set! i (some t) }

partial def TySub.resolve (s : TySub) : Ty → Ty
  | .mv i => match s.vars[i]? with | some (some t) => s.resolve t | _ => .mv i
  | t => t

partial def TySub.unify (s : TySub) (a b : Ty) : Option TySub :=
  match s.resolve a, s.resolve b with
  | .mv i, .mv j => if i == j then some s else some (s.bind i (.mv j))
  | .mv i, t | t, .mv i => some (s.bind i t)
  | .con n as, .con m bs =>
    if n != m || as.length != bs.length then none
    else (as.zip bs).foldlM (fun s (a, b) => s.unify a b) s
  | .arrow a b, .arrow c d => do s.unify a c >>= (·.unify b d)
  | _, _ => none

/-- A scheme with its quantified variables replaced by fresh checker variables. -/
partial def TySub.instantiate (s : TySub) (sc : Scheme) : Ty × TySub :=
  let base := s.vars.size
  let rec go : Ty → Ty
    | .gen i => .mv (base + i)
    | .con n as => .con n (as.map go)
    | .arrow a b => .arrow (go a) (go b)
    | t => t
  (go sc.ty, { vars := s.vars ++ Array.replicate sc.nvars none })

/-- Check a ground value against the expected type, without the parser. -/
partial def checkValue (sig : Signature) (s : TySub) (v : ResultTerm) (expected : Ty) :
    Except String TySub :=
  let lit (n : String) : Except String TySub :=
    match s.unify expected (.con n []) with
    | some s => .ok s
    | none => .error s!"{v} is a {n}, expected {s.resolve expected}"
  match v with
  | .int _ => lit "int"
  | .float _ => lit "float"
  | .str _ => lit "string"
  | .const n => applied n #[]
  | .app h args => applied h args
  | .list xs =>
    let (el, s) := s.fresh
    match s.unify expected (.con "list" [el]) with
    | none => .error s!"{v} is a list, expected {s.resolve expected}"
    | some s => xs.foldlM (fun s x => checkValue sig s x el) s
  | .unbound | .lam | .opaque .. => .error s!"{v} is not a ground value"
where
  /-- `h args` against `expected`, trying each declared type of an overloaded `h`. -/
  applied (h : String) (args : Array ResultTerm) : Except String TySub := do
    let schemes := (sig.consts[h]?).toList ++ (sig.overloads.getD h #[]).toList
    if schemes.isEmpty then throw s!"unknown constant '{h}'"
    let mut lastErr := ""
    for sc in schemes do
      match tryScheme h sc args with
      | .ok s => return s
      | .error e => lastErr := e
    throw lastErr
  tryScheme (h : String) (sc : Scheme) (args : Array ResultTerm) : Except String TySub := do
    let (ty0, s0) := s.instantiate sc
    let mut s := s0
    let mut ty := ty0
    for a in args do
      match s.resolve ty with
      | .arrow d r =>
        s ← checkValue sig s a d
        ty := r
      | _ => throw s!"'{h}' is applied to too many arguments"
    match s.unify ty expected with
    | some s' => return s'
    | none => throw s!"'{h}' has type {s.resolve ty}, expected {s.resolve expected}"

/-- A ground value as an engine term, interning its constants. -/
partial def ResultTerm.toTerm (syms : Symbols) : ResultTerm → Term × Symbols
  | .const n => let (c, syms) := syms.intern n; (.const c, syms)
  | .app h args =>
    let (c, syms) := syms.intern h
    let (as, syms) := args.foldl (init := (#[], syms)) fun (as, sy) a =>
      let (t, sy) := toTerm sy a
      (as.push t, sy)
    (Term.mkApp (.const c) as, syms)
  | .int i => (.lit (.int i), syms)
  | .float b => (.lit (.float (Float.ofBits b)), syms)
  | .str s => (.lit (.str s), syms)
  | .list xs =>
    let (ts, syms) := xs.foldl (init := (#[], syms)) fun (ts, sy) x =>
      let (t, sy) := toTerm sy x
      (ts.push t, sy)
    (ts.foldr (fun x acc => .app (.const cCons) #[x, acc]) (.const cNil), syms)
  | .unbound | .lam | .opaque .. => (.const cFail, syms)

/-- Check one row against the predicate's declared type. -/
def checkRow (sig : Signature) (sc : Scheme) (pred : String) (row : Nat)
    (vals : Array ResultTerm) : Except Error Unit := do
  let some tys := predArgTys sc.ty | throw (.unknownPred pred)
  if tys.length != vals.size then
    throw (.fact pred row 0 s!"{pred} takes {tys.length} arguments, {vals.size} given")
  -- a fresh instance of the predicate's type per row
  let (ty, s0) := ({} : TySub).instantiate sc
  let argTys := ((predArgTys ty).getD []).toArray
  let mut s := s0
  for h : i in [0:vals.size] do
    match checkValue sig s vals[i] (argTys[i]?.getD (.con "prop" [])) with
    | .ok s' => s := s'
    | .error m => throw (Error.fact pred row (i + 1) m)

/-- The fact `c v1 … vn`, interning its constants. -/
def mkFact (c : ConstId) (vals : Array ResultTerm) (syms : Symbols) : ClauseItem × Symbols :=
  let (args, syms) := vals.foldl (init := (#[], syms)) fun (as, sy) v =>
    let (t, sy) := v.toTerm sy
    (as.push t, sy)
  ({ pred := c, clause := { head := Term.mkApp (.const c) args, body := .const cTrue, nvars := 0 } }, syms)

/-- Check one row and turn it into a fact of `c`. -/
def lowerRow (sig : Signature) (sc : Scheme) (pred : String) (c : ConstId) (row : Nat)
    (vals : Array ResultTerm) (syms : Symbols) : Except Error (ClauseItem × Symbols) := do
  checkRow sig sc pred row vals
  return mkFact c vals syms

/-- Check and lower every row; one bad row fails the whole batch. -/
def lowerRows (sig : Signature) (sc : Scheme) (pred : String) (c : ConstId) :
    Nat → List (Array ResultTerm) → Symbols → Except Error (List ClauseItem × Symbols)
  | _, [], syms => .ok ([], syms)
  | i, r :: rs, syms => do
    let (it, syms) ← lowerRow sig sc pred c i r syms
    let (its, syms) ← lowerRows sig sc pred c (i + 1) rs syms
    return (it :: its, syms)

theorem lowerRows_length {sig : Signature} {sc : Scheme} {pred : String} {c : ConstId} :
    ∀ (i : Nat) (rows : List (Array ResultTerm)) (syms : Symbols) (its : List ClauseItem)
      (syms' : Symbols), lowerRows sig sc pred c i rows syms = .ok (its, syms') →
      its.length = rows.length
  | _, [], _, its, _, h => by
    simp only [lowerRows, Except.ok.injEq, Prod.mk.injEq] at h
    simp [← h.1]
  | i, r :: rs, syms, its, syms', h => by
    simp only [lowerRows, bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i p _
      split at h
      · simp at h
      · rename_i q hq
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, lowerRows_length (i + 1) rs p.2 q.1 q.2 hq, List.length_cons]

/-- The predicate a batch adds to: its constant and its declared type. -/
def factTarget (p : CompiledProgram) (pred : String) :
    Except Error (ConstId × Scheme × Symbols) := do
  let some sc := p.sig.consts[pred]? | throw (.unknownPred pred)
  if (predArgTys sc.ty).isNone then throw (.unknownPred pred)
  let (c, syms) := p.syms.intern pred
  return (c, sc, syms)

/-- Append lowered facts to their predicate; its index is rebuilt once, in time linear in the
predicate's clauses. -/
def appendFacts (p : CompiledProgram) (c : ConstId) (its : List ClauseItem) (syms : Symbols) :
    CompiledProgram :=
  let old := p.db.preds.findD c {}
  let spec := if old.clauses.isEmpty then p.indexSpecs.getD c.idx #[] else old.spec
  let pdb := PredDB.ofArray (old.clauses ++ its.toArray.map (·.clause)) spec
  { p with syms, items := p.items ++ its.toArray, db := { preds := p.db.preds.insert c pdb } }

/-- Add ground facts of `pred` as terms, without printing or parsing them. Every row is checked
against the predicate's signature; one ill-typed row rejects the whole batch. The original
program stays valid. First-argument indexing applies to the new facts as to parsed clauses. -/
-- @tg: implements:: [[openspec:elpi-host-api#Bulk fact loading]]
def addFacts (p : CompiledProgram) (pred : String) (rows : Array (Array ResultTerm)) :
    Except Error CompiledProgram := do
  let (c, sc, syms) ← factTarget p pred
  let (its, syms) ← lowerRows p.sig sc pred c 1 rows.toList syms
  return appendFacts p c its syms

/-- A batch is all or nothing: on success the program's clause list is the old one followed by
exactly one fact per row, in order, each a fact of the batch's predicate; on failure there is no
program, and the input program is a value that nothing changed. -/
-- @tg: verifies:: [[openspec:elpi-host-api#Bulk fact loading#Ill-typed fact is rejected]]
theorem addFacts_atomic {p p' : CompiledProgram} {pred : String} {rows : Array (Array ResultTerm)}
    (h : addFacts p pred rows = .ok p') :
    ∃ (c : ConstId) (its : List ClauseItem), its.length = rows.size ∧
      p'.items = p.items ++ its.toArray ∧ ∀ it ∈ its, it.pred = c := by
  simp only [addFacts, bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i t ht
    split at h
    · simp at h
    · rename_i u hu
      simp only [pure, Except.pure, Except.ok.injEq] at h
      refine ⟨t.1, u.1, ?_, ?_, ?_⟩
      · rw [lowerRows_length 1 rows.toList t.2.2 u.1 u.2 hu, Array.length_toList]
      · rw [← h]; rfl
      · intro it hit
        exact lowerRows_pred _ _ _ _ _ hu it hit
where
  lowerRows_pred {sig : Signature} {sc : Scheme} {pred : String} {c : ConstId} :
      ∀ (i : Nat) (rows : List (Array ResultTerm)) (syms : Symbols) (its : List ClauseItem)
        (syms' : Symbols), lowerRows sig sc pred c i rows syms = .ok (its, syms') →
        ∀ it ∈ its, it.pred = c := by
    intro i rows
    induction rows generalizing i with
    | nil =>
      intro syms its syms' h it hit
      simp only [lowerRows, Except.ok.injEq, Prod.mk.injEq] at h
      simp [← h.1] at hit
    | cons r rs ih =>
      intro syms its syms' h it hit
      simp only [lowerRows, bind, Except.bind] at h
      split at h
      · simp at h
      · rename_i p hp
        split at h
        · simp at h
        · rename_i q hq
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.1] at hit
          cases hit with
          | head => exact lowerRow_pred hp
          | tail _ hm => exact ih (i + 1) p.2 q.1 q.2 hq it hm
  lowerRow_pred {sig : Signature} {sc : Scheme} {pred : String} {c : ConstId} {i : Nat}
      {r : Array ResultTerm} {syms : Symbols} {x : ClauseItem × Symbols}
      (h : lowerRow sig sc pred c i r syms = .ok x) : x.1.pred = c := by
    simp only [lowerRow, bind, Except.bind] at h
    split at h
    · simp at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; rfl

end Elpi.Host

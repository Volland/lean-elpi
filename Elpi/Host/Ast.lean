import Elpi.Host.Types

/-!
# Public clause AST

A read-only view of a program's source: its `kind`, `type` and `pred` declarations, its
`accumulate` directives, and every clause with its head, a classified body and its position.
Body goals tell conjunction, disjunction, negation, cut, `pi`, `sigma`, implication, predicate
calls and builtin calls apart, which is what rule analyses (stratification, scope, staging) need.
The view is built from the parsed form and versioned with LeanElpi's minor version; the engine's
internal clause representation stays private.
-/

-- @lat: [[components#Host API]]

namespace Elpi.Host.Ast

/-- A term of the source, with variables and λ-binders by name. -/
inductive Term where
  | const (name : String)
  | var (name : String)
  | int (value : Int)
  | float (value : Float)
  | str (value : String)
  | app (head : Term) (args : List Term)
  | lam (binder : String) (body : Term)
  deriving Repr, Inhabited

mutual
/-- A classified body goal. -/
inductive Goal where
  | true
  | fail
  | cut
  | conj (goals : List Goal)
  | disj (left right : Goal)
  /-- `not G` or `\+ G`. -/
  | not (goal : Goal)
  | pi (binder : String) (body : Goal)
  | sigma (binder : String) (body : Goal)
  /-- `H => G`: the hypothetical clauses `H` hold while `G` runs. -/
  | impl (hyps : List Hyp) (body : Goal)
  /-- A call of a predicate defined by clauses (or not defined at all). -/
  | call (pred : String) (args : List Term)
  /-- A call of a builtin predicate. -/
  | builtin (name : String) (args : List Term)
  /-- A goal whose head is not a constant, such as a variable. -/
  | other (t : Term)
  deriving Repr, Inhabited

/-- A hypothetical clause of an implication goal. -/
inductive Hyp where
  | mk (head : Term) (body : Goal)
  deriving Repr, Inhabited
end

/-! ### Structural equality

Floats compare by their IEEE-754 bits, so `==` is reflexive (also on NaN) and tells `0.0` and
`-0.0` apart: two views are equal exactly when they print the same. -/

mutual
def Term.beq : Term → Term → Bool
  | .const a, .const b | .var a, .var b | .str a, .str b => a == b
  | .int a, .int b => a == b
  | .float a, .float b => a.toBits == b.toBits
  | .app f as, .app g bs => Term.beq f g && Term.beqList as bs
  | .lam x a, .lam y b => x == y && Term.beq a b
  | _, _ => false
def Term.beqList : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => Term.beq a b && Term.beqList as bs
  | _, _ => false
end

instance : BEq Term := ⟨Term.beq⟩

mutual
def Goal.beq : Goal → Goal → Bool
  | .true, .true | .fail, .fail | .cut, .cut => true
  | .conj as, .conj bs => Goal.beqList as bs
  | .disj a b, .disj c d => Goal.beq a c && Goal.beq b d
  | .not a, .not b => Goal.beq a b
  | .pi x a, .pi y b | .sigma x a, .sigma y b => x == y && Goal.beq a b
  | .impl hs a, .impl ks b => Hyp.beqList hs ks && Goal.beq a b
  | .call p as, .call q bs | .builtin p as, .builtin q bs => p == q && Term.beqList as bs
  | .other a, .other b => Term.beq a b
  | _, _ => false
def Goal.beqList : List Goal → List Goal → Bool
  | [], [] => true
  | a :: as, b :: bs => Goal.beq a b && Goal.beqList as bs
  | _, _ => false
def Hyp.beq : Hyp → Hyp → Bool
  | .mk h a, .mk k b => Term.beq h k && Goal.beq a b
def Hyp.beqList : List Hyp → List Hyp → Bool
  | [], [] => true
  | a :: as, b :: bs => Hyp.beq a b && Hyp.beqList as bs
  | _, _ => false
end

instance : BEq Goal := ⟨Goal.beq⟩
instance : BEq Hyp := ⟨Hyp.beq⟩

/-- The predicate a clause head defines, if its head is a constant. -/
def headPred? : Term → Option String
  | .const n => some n
  | .app (.const n) _ => some n
  | _ => none

def Hyp.head : Hyp → Term | .mk h _ => h
def Hyp.body : Hyp → Goal | .mk _ b => b
def Hyp.pred? (h : Hyp) : Option String := headPred? h.head

/-- A clause of the program. -/
structure Clause where
  /-- The defined predicate. -/
  pred : String
  head : Term
  body : Goal
  name? : Option String := none
  pos : Pos
  deriving Repr, Inhabited

/-- The public view of a program's source units. -/
structure Program where
  /-- Kind declarations with their arity. -/
  kinds : Array (String × Nat) := #[]
  /-- `type` declarations of constants, with the declared type. -/
  types : Array (String × TyTerm) := #[]
  /-- `pred` declarations, with modes. -/
  preds : Array PredSig := #[]
  /-- `accumulate` directives, in order. -/
  accumulates : Array String := #[]
  /-- The clauses of the units themselves (not of accumulated libraries), in order. -/
  clauses : Array Clause := #[]
  deriving Inhabited

/-- Two clauses agree on everything but their position. -/
def Clause.sameSource (a b : Clause) : Bool :=
  a.pred == b.pred && a.head == b.head && a.body == b.body && a.name? == b.name?

/-- A construct of the source that the view does not represent, with where it starts.
`kind` is one of the names listed at `Unsupported.kinds`. -/
structure Unsupported where
  kind : String
  pos : Pos
  deriving Repr, Inhabited, BEq

/-- Every `Unsupported.kind` that `Host.parseAst` and `Host.parseGoalAst` report:
- `kind-decl`, `type-decl`, `pred-decl` (with its modes), `typeabbrev`: declarations;
- `accumulate`, `namespace` (the block; its clauses are in the view, qualified),
  `constraint-block` and each `chr-rule` in it, `macro` (a definition; its uses are expanded);
- `clause-name` (`:name`; the name is also kept in `Clause.name?`) and `clause-attribute`
  (`:before`, `:after`, `:index` or any other attribute, on a clause or a declaration);
- `non-predicate-head`: a clause whose head is not a constant or an application of one;
- `spill`: `{G}` (the view shows the clause after spilling is eliminated);
- `hypothetical-pi`: `pi x\` over a hypothetical clause (the view drops the binder);
- `lean-quote`: a Lean quotation `{{ … }}` (the view shows it as a constant). -/
def Unsupported.kinds : List String :=
  ["kind-decl", "type-decl", "pred-decl", "typeabbrev", "accumulate", "namespace",
   "constraint-block", "chr-rule", "macro", "clause-name", "clause-attribute",
   "non-predicate-head", "spill", "hypothetical-pi", "lean-quote"]

/-! ### Building the view -/

partial def termOf : STm → Term
  | .const n _ => .const n
  | .var n _ => .var n
  | .int i _ => .int i
  | .float f _ => .float f
  | .str s _ => .str s
  | .app f args _ => .app (termOf f) (args.map termOf)
  | .lam x b _ => .lam x (termOf b)
  | .spill g _ => termOf g
  | .quote t _ => .const s!"\{\{{t}}}"
  | .term _ _ _ _ => .const "<lean term>"

def callOf (builtins : Std.HashSet String) (n : String) (args : List Term) : Goal :=
  if builtins.contains n then .builtin n args else .call n args

mutual
/-- Classify a goal; `builtins` names the predicates implemented natively. -/
partial def goalOf (builtins : Std.HashSet String) : STm → Goal
  | .const "true" _ => .true
  | .const "fail" _ => .fail
  | .const "!" _ => .cut
  | .app (.const "," _) gs _ => .conj (gs.foldr (fun g acc => conjuncts builtins g ++ acc) [])
  | .app (.const ";" _) [a, b] _ => .disj (goalOf builtins a) (goalOf builtins b)
  | .app (.const "not" _) [g] _ | .app (.const "\\+" _) [g] _ => .not (goalOf builtins g)
  | .app (.const "pi" _) [.lam x b _] _ => .pi x (goalOf builtins b)
  | .app (.const "sigma" _) [.lam x b _] _ => .sigma x (goalOf builtins b)
  | .app (.const "=>" _) [h, b] _ => .impl (hypsOf builtins h) (goalOf builtins b)
  | .app (.const "<=" _) [b, h] _ => .impl (hypsOf builtins h) (goalOf builtins b)
  | .const n _ => callOf builtins n []
  | .app (.const n _) args _ => callOf builtins n (args.map termOf)
  | .spill g _ => goalOf builtins g
  | t => .other (termOf t)

partial def conjuncts (builtins : Std.HashSet String) (g : STm) : List Goal :=
  match goalOf builtins g with
  | .conj gs => gs
  | g' => [g']

/-- The clauses of an implication's left side: one clause, a conjunction or a list of them. -/
partial def hypsOf (builtins : Std.HashSet String) : STm → List Hyp
  | .app (.const "," _) hs _ => hs.flatMap (hypsOf builtins)
  | .app (.const "::" _) [h, rest] _ => hypsOf builtins h ++ hypsOf builtins rest
  | .const "[]" _ => []
  | .app (.const ":-" _) [h, b] _ => [.mk (termOf h) (goalOf builtins b)]
  | .app (.const "pi" _) [.lam _ b _] _ => hypsOf builtins b
  | h => [.mk (termOf h) .true]
end

/-- One clause as the view: head, classified body, name and position. -/
def clauseOf (builtins : Std.HashSet String) (attrs : Attrs) (t : STm) (pos : Pos) :
    Option Clause :=
  let (h, b) := match t with
    | .app (.const ":-" _) [h, b] _ => (h, some b)
    | t => (t, none)
  let head := termOf h
  (headPred? head).map fun pred =>
    { pred, head, body := (b.map (goalOf builtins)).getD .true, name? := attrs.name, pos }

/-- The `accumulate` directives of a parsed unit, including those inside namespaces. -/
partial def accumulatesOf : List Decl → List String
  | [] => []
  | .accumulate f _ :: ds => f :: accumulatesOf ds
  | .ns _ inner _ :: ds => accumulatesOf inner ++ accumulatesOf ds
  | _ :: ds => accumulatesOf ds

/-! ### What the view leaves out -/

/-- The positions of the spills `{G}` of a term. -/
partial def spillsOf : STm → List Pos
  | .spill g p => p :: spillsOf g
  | .app f as _ => spillsOf f ++ as.flatMap spillsOf
  | .lam _ b _ => spillsOf b
  | _ => []

mutual
/-- The `pi` binders over hypothetical clauses in a goal, following `goalOf`. -/
partial def hypPisOfGoal : STm → List Pos
  | .app (.const "," _) gs _ => gs.flatMap hypPisOfGoal
  | .app (.const ";" _) [a, b] _ => hypPisOfGoal a ++ hypPisOfGoal b
  | .app (.const "not" _) [g] _ | .app (.const "\\+" _) [g] _ => hypPisOfGoal g
  | .app (.const "pi" _) [.lam _ b _] _ | .app (.const "sigma" _) [.lam _ b _] _ =>
    hypPisOfGoal b
  | .app (.const "=>" _) [h, b] _ | .app (.const "<=" _) [b, h] _ =>
    hypPisOfHyps h ++ hypPisOfGoal b
  | .spill g _ => hypPisOfGoal g
  | _ => []

/-- The same on the left of an implication, following `hypsOf`. -/
partial def hypPisOfHyps : STm → List Pos
  | .app (.const "," _) hs _ => hs.flatMap hypPisOfHyps
  | .app (.const "::" _) [h, rest] _ => hypPisOfHyps h ++ hypPisOfHyps rest
  | .app (.const ":-" _) [_, b] _ => hypPisOfGoal b
  | .app (.const "pi" _) [.lam _ b _] p => p :: hypPisOfHyps b
  | _ => []
end

/-- What the view of a clause term leaves out: its spills, the `pi` binders of its
hypothetical clauses and, if it defines no predicate, its head. -/
def clauseUnsupported (t : STm) : List Unsupported :=
  let (h, b) := match t with
    | .app (.const ":-" _) [h, b] _ => (h, some b)
    | t => (t, none)
  let head := if (headPred? (termOf h)).isNone then [{ kind := "non-predicate-head", pos := h.pos }]
    else []
  head ++ (spillsOf t).map ({ kind := "spill", pos := · }) ++
    ((b.map hypPisOfGoal).getD []).map ({ kind := "hypothetical-pi", pos := · })

/-- What the view leaves out of parsed declarations, in order, inside namespaces too. -/
partial def declsUnsupported : List Decl → List Unsupported
  | [] => []
  | d :: ds =>
    let here : List Unsupported := match d with
      | .kind _ _ p => [{ kind := "kind-decl", pos := p }]
      | .type _ _ p => [{ kind := "type-decl", pos := p }]
      | .pred _ _ p _ => [{ kind := "pred-decl", pos := p }]
      | .typeabbrev _ _ _ p => [{ kind := "typeabbrev", pos := p }]
      | .accumulate _ p => [{ kind := "accumulate", pos := p }]
      | .ns _ inner p => { kind := "namespace", pos := p } :: declsUnsupported inner
      | .constraint _ rules p =>
        { kind := "constraint-block", pos := p } :: rules.map ({ kind := "chr-rule", pos := ·.pos })
      | .clause _ t _ => clauseUnsupported t
    here ++ declsUnsupported ds

open Parser in
/-- What the view leaves out that only the tokens show: macro definitions, attributes (at the
start of a declaration) and Lean quotations. -/
def tokensUnsupported (toks : Array Token) : List Unsupported := Id.run do
  let mut out : Array Unsupported := #[]
  let mut i := 0
  while i < toks.size do
    let t := toks[i]!
    let atStart := i == 0 || match toks[i - 1]!.tok with
      | .dot | .lc | .rc => true
      | _ => false
    match t.tok with
    | .quote _ => out := out.push { kind := "lean-quote", pos := t.pos }; i := i + 1
    | .ident "macro" =>
      if atStart && (toks[i + 1]?.map (·.tok)) == some (.sym "@") then
        out := out.push { kind := "macro", pos := t.pos }
      i := i + 1
    | .sym ":" =>
      if atStart then
        -- the attributes of one declaration, skipped as `parseDecl` does
        let mut j := i
        let mut more := true
        while more do
          match (toks[j]?.map (·.tok) : Option Tok), (toks[j + 1]?.map (·.tok) : Option Tok) with
          | some (.sym ":"), some (.ident a) =>
            out := out.push { kind := if a == "name" then "clause-name" else "clause-attribute",
                              pos := toks[j]!.pos }
            j := j + 2
            if a == "name" || a == "before" || a == "after" then j := j + 1
            else if a == "index" && (toks[j]?.map (·.tok)) == some .lp then
              let mut depth := 0
              let mut go := true
              while go && j < toks.size do
                match toks[j]!.tok with
                | .lp => depth := depth + 1
                | .rp => depth := depth - 1
                | .eof => go := false
                | _ => pure ()
                j := j + 1
                if depth == 0 then go := false
          | _, _ => more := false
        i := max j (i + 1)
      else i := i + 1
    | _ => i := i + 1
  return out.toList

end Elpi.Host.Ast

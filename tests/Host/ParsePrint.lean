import TestUtil
open Elpi TestUtil
open Elpi.Host.Ast (Unsupported)

/-! Parse-only clause AST (`Host.parseAst`, `Host.parseGoalAst`) and printing it back
(`Host.Ast.*.print`). -/

private def parsed (src : String) : IO (Host.Ast.Program × List Unsupported) :=
  match Host.parseAst [("u", src)] with
  | .ok r => pure r
  | .error e => fail s!"parseAst failed: {e}\n{src}"

/-- `print` then `parseAst` gives the same clauses back, with nothing unsupported; and printing
is a fixed point. -/
private def roundTrip (src : String) : IO Unit := do
  let (p, us) ← parsed src
  unless us.isEmpty do fail s!"unexpected unsupported {repr us} in\n{src}"
  let text := p.print
  let (q, us') ← parsed text
  unless us'.isEmpty do fail s!"printed text has unsupported {repr us'}:\n{text}"
  check (p.clauses.size == q.clauses.size) s!"clause count changed:\n{src}\n---\n{text}"
  for (a, b) in p.clauses.toList.zip q.clauses.toList do
    unless a.sameSource b do
      fail s!"clause changed:\n{repr a}\n---\n{repr b}\nprinted:\n{text}"
  expectEq q.print text "printing is a fixed point"

private def goalTrip (src : String) : IO Unit := do
  let (g, us) ← match Host.parseGoalAst src with
    | .ok r => pure r
    | .error e => fail s!"parseGoalAst failed: {e}"
  unless us.isEmpty do fail s!"unexpected unsupported {repr us}"
  let text := g.print
  match Host.parseGoalAst text with
  | .ok (g', []) => unless g == g' do fail s!"goal changed: {repr g} vs {repr g'} via {text}"
  | .ok (_, us) => fail s!"printed goal has unsupported {repr us}"
  | .error e => fail s!"printed goal {text} does not parse: {e}"

/-- The corpus: every form of the view, with operators at every precedence. -/
def corpus : List String := [
  "p.", "p a.", "p X Y _ _Z.", "p (f a) [a, b, c] [] [X | T] [a, b | T].",
  "p 0 42 -7 123456789012345678901234567890.",
  "p \"\" \"plain\" \"q\\\"uote\" \"back\\\\slash\" \"nl\\nand\\ttab\" \"üñí €\".",
  "p 0.5 1.25 3.0 0.1 2.718281828459045 100000000000000000000.0.",
  "p :- q, r, s.", "p :- q ; r.", "p :- (q ; r), s.", "p :- q, (r ; s).", "p :- (q, r) ; s.",
  "p :- q ; r ; s.", "p :- not q.", "p X :- not (q X, r X).", "p :- !.", "p :- q, !, fail.",
  "p :- true, fail.",
  "p X :- pi x\\ q x X.", "p :- sigma Y\\ q Y, r Y.", "p :- pi x\\ pi y\\ q x y.",
  "p :- (pi x\\ q x), r.", "p :- pi x y\\ q x y.",
  "p :- q => r.", "p X :- q X a => r X.", "p :- (q :- r) => s.",
  "p :- (q X :- r X, s X) => t X.", "p :- [q, (r :- s)] => t.", "p :- q => r => s.",
  "p :- (q => r) => s.", "p :- s <= q.", "p :- (q => r), s.", "p :- q => (r, s).",
  "p X :- X = f Y, Y is 1 + 2 * 3, Y < 10, Y =< 10, Y >= 0, Y > -1, X == X.",
  "p X :- X is (1 + 2) * 3, X is 1 - (2 - 3), X is 1 - 2 - 3.",
  "p X :- X is 7 div 2 mod 3, X is 2 ^ 3.",
  "p X :- X = (a = b), X = (a, b), X = (a ; b), X = (a :- b).",
  "p X :- X = (=), X = (is), X = (,), X = (::), X = (-).",
  "p X :- X = [a = b, (c, d), x\\ y], X = [ -1, -2].",
  "p F :- F = x\\ f x, F = (x\\ x) a, G = f (x\\ x) b.",
  "p :- X a b, X.", "p :- (f a) b.", "p X :- std.map.find X 1 V, std.length [] 0.",
  "p X :- print X, X = \"done\".",
  "(type) a.", "(kind) a :- (pred) b.",
  "p a :- q a :- r.",
  "f (pi x\\ g x).", "p (g X\\ h X) c.",
  "p M X :- M |- q X.", "p M :- M |- (q, r), s.", "p M N :- M |- N |- q.",
  "p N :- N != 1, N != \"\".", "p X :- X = (!=), X = (|-).",
  "p X :- \\+ q X.", "p X :- \\+ (q X, r X), s.", "p X :- \\+ X = 1.", "p M :- M |- \\+ q.",
  "p [H | -1]."
]

-- `\+ G` binds tighter than `,`; `M |- G` tighter than `,` and to the right.
-- @tg: verifies:: [[openspec:elpi-host-api#Parse-only clause AST]]
#eval show IO Unit from do
  let body (src : String) : IO Elpi.Host.Ast.Goal := match Host.parseAst [("u", src)] with
    | .ok (p, []) => match p.clauses.toList with
      | [c] => pure c.body
      | _ => fail "one clause expected"
    | _ => fail s!"{src} does not parse"
  let b ← body "p :- \\+ q, r."
  unless b == .conj [.not (.call "q" []), .call "r" []] do fail s!"\\+ precedence: {repr b}"
  let b ← body "p M :- M |- q, r."
  unless b == .conj [.call "|-" [.var "M", .const "q"], .call "r" []] do fail s!"|- precedence: {repr b}"
  let b ← body "p N :- N != 1."
  unless b == .call "!=" [.var "N", .int 1] do fail s!"!=: {repr b}"

-- @tg: verifies:: [[openspec:elpi-host-api#Printed clause AST#Printed clauses parse back]]
#eval show IO Unit from do
  for src in corpus do roundTrip src
  -- the whole corpus as one program
  roundTrip ("\n".intercalate corpus)

-- names survive too, but they are reported
#eval show IO Unit from do
  let (p, us) ← parsed ":name \"first\" p :- q.\n:name \"a \\\"b\\\"\" r."
  expectEq (us.map (·.kind)) ["clause-name", "clause-name"] "names are reported"
  let (q, _) ← parsed p.print
  check (p.clauses.toList.zip q.clauses.toList |>.all fun (a, b) => a.sameSource b) "names round-trip"
  expectEq (q.clauses.map (·.name?)).toList [some "first", some "a \"b\""] "names"

-- goals
#eval show IO Unit from do
  for g in ["p X", "?- p X, q.", "X = 1 ; X = 2", "pi x\\ p x => q x", "not (p X)", "!",
            "X is 3 - -2", "(p :- q) => r", "Y = [x\\ x, -1]", "sigma X\\ X = f 1.5"] do
    goalTrip g

-- printing: a few canonical spellings
#eval show IO Unit from do
  let (p, _) ← parsed "p :- s <= q.\np :- (q, r), s.\np :- true.\np X :- X = [1 | [2 | []]].\np :- (pi x\\ q x), r.\n(type) a."
  expectEq p.print
    "p :- q => s.\np :- q, r, s.\np.\np X :- X = [1, 2].\np :- (pi x\\ q x), r.\n(type a).\n"
    "canonical spelling"

/-- `src` reports exactly the kinds `want`, at `(line, col)`. -/
private def reports (src : String) (want : List (String × Nat × Nat)) : IO Unit := do
  let (_, us) ← parsed src
  let got := us.map fun u => (u.kind, u.pos.line, u.pos.col)
  unless got == want do fail s!"{src}: expected {want}, got {got}"
  check (us.all (·.pos.file == "u")) "positions are in the unit"
  check (us.all (Host.Ast.Unsupported.kinds.contains ·.kind)) "kinds are listed"

-- @tg: verifies:: [[openspec:elpi-host-api#Parse-only clause AST#Unsupported constructs are reported]]
#eval show IO Unit from do
  reports "p.\nkind person type." [("kind-decl", 2, 0)]
  reports "type alice person." [("type-decl", 1, 0)]
  reports "p.\n  pred q i:int, o:string." [("pred-decl", 2, 2)]
  reports "typeabbrev t int." [("typeabbrev", 1, 0)]
  reports "accumulate leq.\np." [("accumulate", 1, 0)]
  reports "namespace ns {\n  q.\n  type c t.\n}" [("namespace", 1, 0), ("type-decl", 3, 2)]
  reports "constraint p {\n  rule (p X) <=> (q X).\n}"
    [("constraint-block", 1, 0), ("chr-rule", 2, 2)]
  reports "macro @twice X :- (X, X).\np :- @twice q." [("macro", 1, 0)]
  reports "p.\n:name \"n\" q." [("clause-name", 2, 0)]
  reports ":before \"n\" q.\n:after \"m\" :index (1 _) r."
    [("clause-attribute", 1, 0), ("clause-attribute", 2, 0), ("clause-attribute", 2, 11)]
  reports ":index (1) pred q i:int." [("clause-attribute", 1, 0), ("pred-decl", 1, 11)]
  reports "p.\nX :- q.\n3." [("non-predicate-head", 2, 0), ("non-predicate-head", 3, 0)]
  reports "p X :- q {r X}." [("spill", 1, 9)]
  reports "p :- (pi x\\ q x) => r." [("hypothetical-pi", 1, 6)]
  reports "p :- q {{ Nat }}." [("lean-quote", 1, 7)]
  -- the view keeps the clauses around unsupported constructs
  let (p, _) ← parsed "namespace ns {\n  q :- r.\n}\nkind k type.\np :- ns.q."
  expectEq (p.clauses.map (·.pred)).toList ["ns.q", "p"] "clauses inside a namespace are qualified"
  check (p.kinds.isEmpty && p.types.isEmpty && p.preds.isEmpty && p.accumulates.isEmpty)
    "declarations are only reported"

-- goals report their spills, quotes and hypothetical binders; syntax errors are located
#eval show IO Unit from do
  match Host.parseGoalAst "p {q X}, (pi x\\ r x) => s" with
  | .ok (_, us) =>
    expectEq (us.map fun u => (u.kind, u.pos.col)) [("spill", 2), ("hypothetical-pi", 10)] "goal"
  | .error e => fail s!"{e}"
  match Host.parseGoalAst "p (" with
  | .error (.located [d]) => expectEq d.unit "<goal>" "goal errors are located"
  | _ => fail "expected a located error"
  match Host.parseAst [("a", "p."), ("b", "q :- .")] with
  | .error (.located [d]) => expectEq (d.unit, d.line) ("b", 1) "the unit and line of the error"
  | _ => fail "expected a located error"

-- builtins are told apart without compiling, unless the program defines them
-- @tg: verifies:: [[openspec:elpi-host-api#Parse-only clause AST#Parse-only view agrees with the compiled one]]
#eval show IO Unit from do
  let (p, _) ← parsed "p X :- X > 1, q X.\nq _."
  match (p.clauses[0]?).map (·.body) with
  | some (.conj [.builtin ">" _, .call "q" _]) => pure ()
  | b => fail s!"unexpected body {repr b}"
  -- parseAst agrees with ast on a program that compiles
  let src := "pred q i:int.\nq X :- X > 1, std.length [X] 1, not (X = 2).\nq 0."
  let (p, _) ← parsed src
  match Host.ast [("u", src)] with
  | .ok a =>
    check (a.clauses.toList.zip p.clauses.toList |>.all fun (x, y) => x.sameSource y)
      "parseAst and ast agree"
  | .error e => fail s!"{e}"

/-! ### Generated views

A seeded generator of goals and clauses in the image of the parser view (operators of every
precedence nested in each other, λ in every position, random float bits); each is printed,
parsed back and compared. -/

namespace Gen
open Host.Ast (Goal Hyp)
abbrev Term := Host.Ast.Term

abbrev G := StateM Nat

def next (n : Nat) : G Nat := do
  let s ← get
  let s' := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set s'
  return (s' >>> 33) % n

def pick {α : Type} [Inhabited α] (xs : List α) : G α := do return xs[← next xs.length]!

def float : G Float := do
  let hi ← next (2 ^ 31)
  let lo ← next (2 ^ 32)
  let bits := (UInt64.ofNat hi <<< 32 ||| UInt64.ofNat lo) &&& 0x7FEFFFFFFFFFFFFF
  -- clear the sign; an all-ones exponent is not a finite float
  let bits := if (bits >>> 52) &&& 0x7FF == 0x7FF then bits &&& 0x3FFFFFFFFFFFFFFF else bits
  return Float.ofBits bits

def ops : List String :=
  ["=", "is", "+", "-", "*", ",", ";", "=>", ":-", "<", "=<", "div", "^", "->", "==", "i<", "mod"]

partial def term (d : Nat) : G Term := do
  let k ← next (if d == 0 then 6 else 13)
  match k with
  | 0 => return .const (← pick ["a", "b", "[]", "!", "foo.bar", "x", "true", "q'"])
  | 1 => return .var (← pick ["X", "Y", "_", "_Z", "X1"])
  | 2 => return .int (← pick [0, 7, -3, 123456789012345678901234567890, -100])
  | 3 => return .float (← float)
  | 4 => return .str (← pick ["", "s", "a\"b\\c\nd\te", "100%", "{x}"])
  | 5 => return .const (← pick ["=", ",", "::", "is", "-", "=>"])
  | 6 | 7 =>
    let n := (← next 3) + 1
    let args ← (List.range n).mapM fun _ => term (d - 1)
    return .app (.const (← pick ["f", "g", "pi", "sigma", "not"])) args
  | 8 | 9 => return .app (.const (← pick ops)) [← term (d - 1), ← term (d - 1)]
  | 10 => return .lam (← pick ["x", "Y"]) (← term (d - 1))
  | 11 =>
    let n ← next 3
    let xs ← (List.range n).mapM fun _ => term (d - 1)
    let tl ← if (← next 2) == 0 then pure (.const "[]") else term (d - 1)
    return xs.foldr (fun x acc => .app (.const "::") [x, acc]) tl
  | _ =>
    let heads : List Term := [.var "X", .app (.const "f") [.const "a"], .lam "x" (.const "x")]
    return .app (← pick heads) [← term (d - 1)]

mutual
partial def goal (d : Nat) : G Goal := do
  let k ← next (if d == 0 then 6 else 14)
  match k with
  | 0 => return .true
  | 1 => return .fail
  | 2 => return .cut
  | 3 => return .call (← pick ["p", "q", "std.r"]) []
  | 4 => return .other (← pick [.var "X", .int 3])
  | 5 => return .call "=" [← term 1, ← term 1]
  | 6 =>
    let n := (← next 2) + 2
    return .conj (← (List.range n).mapM fun _ => nonConj (d - 1))
  | 7 => return .disj (← goal (d - 1)) (← goal (d - 1))
  | 8 => return .not (← goal (d - 1))
  | 9 => return .pi (← pick ["x", "y"]) (← goal (d - 1))
  | 10 => return .sigma (← pick ["X", "y"]) (← goal (d - 1))
  | 11 =>
    let n := (← next 2) + 1
    return .impl (← (List.range n).mapM fun _ => hyp (d - 1)) (← goal (d - 1))
  | 12 => return .call (← pick ["p", "q", "std.r"]) (← (List.range ((← next 3) + 1)).mapM fun _ => term 2)
  | _ => return .builtin (← pick ["is", "<"]) [← term 2, ← term 2]

partial def nonConj (d : Nat) : G Goal := do
  match ← goal d with
  | .conj _ => return .call "p" [.const "a"]
  | g => return g

partial def hyp (d : Nat) : G Hyp := do
  let arg ← term 1
  let head : Term := if (← next 2) == 0 then .const "h" else .app (.const "h") [arg]
  let body ← if (← next 2) == 0 then pure .true else goal d
  return .mk head body
end

end Gen

#eval show IO Unit from do
  let mut seed := 2026
  for _ in [0:400] do
    let (g, s) := (Gen.goal 4).run seed
    seed := s
    let text := g.print
    match Host.parseGoalAst text with
    | .ok (g', []) => unless g == g' do fail s!"goal changed:\n{repr g}\n{repr g'}\nvia {text}"
    | .ok (_, us) => fail s!"printed goal has unsupported {repr us}: {text}"
    | .error e => fail s!"printed goal does not parse: {e}\n{text}"
  -- the same goals as clause bodies, with generated heads
  let mut clauses : Array Host.Ast.Clause := #[]
  for _ in [0:200] do
    let ((args, body), s) := (do
      let n ← Gen.next 3
      let args ← (List.range n).mapM fun _ => Gen.term 2
      return (args, ← Gen.goal 3) : Gen.G _).run seed
    seed := s
    let head : Host.Ast.Term := if args.isEmpty then .const "p" else .app (.const "p") args
    clauses := clauses.push { pred := "p", head, body, pos := {} }
  let text := ({ clauses } : Host.Ast.Program).print
  match Host.parseAst [("u", text)] with
  | .ok (q, []) =>
    for (a, b) in clauses.toList.zip q.clauses.toList do
      unless a.sameSource b do fail s!"clause changed:\n{repr a}\n{repr b}\nvia {a.print}"
    expectEq q.clauses.size clauses.size "clause count"
  | .ok (_, us) => fail s!"printed program has unsupported {repr (us.take 3)}"
  | .error e => fail s!"printed program does not parse: {e}"

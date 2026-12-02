import Elpi.Host.Ast

/-!
# Printing the clause AST

Concrete ELPI source for the public AST, which the parser reads back to the same view: terms,
goals, clauses and programs. Parentheses follow the parser's operator table
(`Parser.infixInfo`): a subterm is parenthesised exactly when, written bare, the parser would
group it differently. Each value has one spelling: lists in `[a, b | T]` form, `=>` for
implications (`<=` is never printed), `not G` for negation, a clause without body as a fact,
and several hypothetical clauses as a list.
-/

-- @lat: [[components#Host API]]

namespace Elpi.Host.Ast

/-! ### Lexical forms -/

/-- `s` lexes as one identifier (lowercase start, as `Parser.lex` reads it). -/
def isIdentName (s : String) : Bool :=
  match s.toList with
  | c :: cs => Parser.isIdStart c && rest cs
  | [] => false
where
  rest : List Char → Bool
  | [] => true
  | '.' :: d :: cs => d.isAlphanum && rest (d :: cs)
  | c :: cs => Parser.isIdChar c && rest cs

/-- A string literal: `"` and `\` are escaped, newline and tab are written `\n` and `\t`. -/
def quoteString (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => acc ++ esc c) "" ++ "\""
where
  esc : Char → String
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\t' => "\\t"
  | c => c.toString

/-- The digits of `n` with a decimal point `d ≥ 1` places from the right. -/
private def withPoint (n d : Nat) : String :=
  let s := toString n
  let s := if s.length ≤ d then String.ofList (List.replicate (d + 1 - s.length) '0') ++ s else s
  let k := s.length - d
  String.ofList (s.toList.take k) ++ "." ++ String.ofList (s.toList.drop k)

/-- `m · 2^e · 10^d`, rounded to the nearest integer (halves up). -/
private def scaled (m : Nat) (e : Int) (d : Nat) : Nat :=
  if e ≥ 0 then m * 2 ^ e.toNat * 10 ^ d
  else
    let den := 2 ^ (-e).toNat
    let q := m * 10 ^ d / den
    let r := m * 10 ^ d % den
    if 2 * r ≥ den then q + 1 else q

/-- A float literal: the shortest `digits.digits` that `Parser.lex` reads back to the same
bits. A negative float, `-0.0`, infinities and NaN have no literal that the parser reads back;
they are printed as Lean prints them. -/
def floatLiteral (f : Float) : String :=
  let bits := f.toBits
  let neg := bits >>> 63 == 1
  let ex := ((bits >>> 52) &&& 0x7FF).toNat
  let frac := (bits &&& 0xFFFFFFFFFFFFF).toNat
  if neg || ex == 0x7FF then toString f
  else
    let m := if ex == 0 then frac else frac + 2 ^ 52
    let e : Int := (if ex == 0 then 1 else (ex : Int)) - 1075
    let rec go (d fuel : Nat) : String :=
      let n := scaled m e d
      if (Float.ofScientific n true d).toBits == bits then withPoint n d
      else match fuel with
        | 0 => withPoint n d
        | fuel + 1 => go (d + 1) fuel
    go 1 1100

/-- `(s)`, with a blank before a leading `-` so that a negative literal stays one token. -/
private def paren (s : String) : String :=
  "(" ++ (if s.startsWith "-" then " " else "") ++ s ++ ")"

/-- The words that start a declaration: a clause head starting with one is parenthesised. -/
def declKeywords : List String :=
  ["kind", "type", "pred", "typeabbrev", "accumulate", "namespace", "constraint", "shorten",
   "external", "chr", "mode", "macro"]

/-- A constant as an atom: operators are parenthesised, `(op)`. -/
def constAtom (n : String) : String :=
  if n == "[]" || n == "!" then n
  else if n == "," || n == ";" || (Parser.infixInfo n).isSome then "(" ++ n ++ ")"
  else n

/-- A declared name in a `kind`, `type` or `pred` declaration. -/
def declName (n : String) : String :=
  if isIdentName n && (Parser.infixInfo n).isNone || n == "[]" then n else "(" ++ n ++ ")"

/-! ### Terms -/

/-- The operator an application is printed with, `(precedence, left bound, right bound)`: a
binary application of an operator of the table, other than `::` (a list) and `&` (read as `,`). -/
def infixOf? : Term → Option (String × Nat × Nat × Nat)
  | .app (.const op) [_, _] =>
    if op == "::" || op == "&" then none
    else (Parser.infixInfo op).map fun (p, l, r) => (op, p, l, r)
  | _ => none

/-- The items and the tail of a `::` chain. -/
def listOf : Term → List Term × Term
  | .app (.const "::") [h, t] => let (xs, tl) := listOf t; (h :: xs, tl)
  | t => ([], t)

mutual
/-- Print `t` where the parser reads an expression of precedence at least `min`, followed by
the infix operator of precedence `follow` (or by nothing that an operator could absorb). -/
partial def Term.fmt (t : Term) (min : Nat) (follow : Option Nat) : String :=
  match infixOf? t, t with
  | some (op, p, lb, rb), .app _ [a, b] =>
    if p ≥ min && follow.all (· < rb) then
      let sep := if op == "," then ", " else " " ++ op ++ " "
      Term.fmt a lb (some p) ++ sep ++ Term.fmt b rb follow
    else paren (Term.fmt t 0 none)
  | _, .lam x b =>
    if follow.isNone then x ++ "\\ " ++ Term.fmt b 0 none else paren (Term.fmt t 0 none)
  | _, .app (.const "::") [_, _] => Term.atom t
  | _, .app (.const "\\+") [a] => paren ("\\+ " ++ Term.atom a)
  | _, .app (.const q) [.lam ..] =>
    -- `pi x\ G` reads best whole: parenthesised as a λ is when something follows
    if (q == "pi" || q == "sigma") && follow.isSome then paren (Term.fmt t 0 none)
    else match t with
      | .app h args => Term.fmtApp h args follow
      | t => Term.atom t
  | _, .app h args => Term.fmtApp h args follow
  | _, t => Term.atom t

/-- An application `h a₁ … aₙ`: the arguments are atoms, except a last λ when nothing follows
(but not after `pi` or `sigma` with several arguments, which the parser would read as
`pi x y\` binding several names). -/
partial def Term.fmtApp (h : Term) (args : List Term) (follow : Option Nat) : String :=
  let multiBinder := match h with
    | .const "pi" | .const "sigma" => args.length ≥ 2
    | _ => false
  let head := match h with
    | .app .. | .lam .. => paren (Term.fmt h 0 none)
    | _ => Term.atom h
  let n := args.length
  let rec go : Nat → List Term → List String
    | _, [] => []
    | i, a :: as =>
      let s := match a with
        | .lam .. => if i + 1 == n && follow.isNone && !multiBinder then Term.fmt a 0 none
                     else paren (Term.fmt a 0 none)
        | _ => Term.atom a
      s :: go (i + 1) as
  " ".intercalate (head :: go 0 args)

/-- A term in argument position: constants, variables, literals and lists bare, everything
else in parentheses. -/
partial def Term.atom (t : Term) : String :=
  match t with
  | .const n => constAtom n
  | .var n => n
  | .int i => toString i
  | .float f => floatLiteral f
  | .str s => quoteString s
  | .app (.const "::") [_, _] =>
    let (xs, tl) := listOf t
    let n := xs.length
    let items := xs.zipIdx.map fun (x, i) => Term.fmt x 111 (if i + 1 == n then none else some 110)
    let body := ", ".intercalate items
    let body := match tl with
      | .const "[]" => body
      | tl => body ++ " | " ++ Term.fmt tl 111 none
    "[" ++ (if body.startsWith "-" then " " else "") ++ body ++ "]"
  | t => paren (Term.fmt t 0 none)
end

-- @tg: implements:: [[openspec:elpi-host-api#Printed clause AST]]
/-- Concrete syntax for a term, read back by the parser to the same term. -/
def Term.print (t : Term) : String := t.fmt 0 none

/-! ### Goals and clauses -/

mutual
/-- A goal as the term the parser classifies back to it. -/
partial def Goal.toTerm : Goal → Term
  | .true => .const "true"
  | .fail => .const "fail"
  | .cut => .const "!"
  | .conj [] => .const ","
  | .conj [g] => .app (.const ",") [g.toTerm]
  | .conj (g :: h :: gs) => .app (.const ",") [g.toTerm, Goal.conjTerm (h :: gs)]
  | .disj a b => .app (.const ";") [a.toTerm, b.toTerm]
  | .not g => .app (.const "not") [g.toTerm]
  | .pi x b => .app (.const "pi") [.lam x b.toTerm]
  | .sigma x b => .app (.const "sigma") [.lam x b.toTerm]
  | .impl hs b => .app (.const "=>") [Hyp.listTerm hs, b.toTerm]
  | .call p [] | .builtin p [] => .const p
  | .call p args | .builtin p args => .app (.const p) args
  | .other t => t

/-- A conjunction of at least one goal, nested to the right. -/
partial def Goal.conjTerm : List Goal → Term
  | [] => .const "true"
  | [g] => g.toTerm
  | g :: gs => .app (.const ",") [g.toTerm, Goal.conjTerm gs]

/-- A hypothetical clause: its head, or `head :- body`. -/
partial def Hyp.toTerm : Hyp → Term
  | .mk h .true => h
  | .mk h b => .app (.const ":-") [h, b.toTerm]

/-- The left side of an implication: one clause, or a list of them. -/
partial def Hyp.listTerm : List Hyp → Term
  | [h] => h.toTerm
  | hs => hs.foldr (fun h acc => .app (.const "::") [h.toTerm, acc]) (.const "[]")
end

/-- Concrete syntax for a goal, such as the text of a query. -/
def Goal.print (g : Goal) : String := g.toTerm.print

/-- The identifier a text starts with. -/
private def leadingIdent (s : String) : String :=
  String.ofList (s.toList.takeWhile Parser.isIdChar)

/-- A clause, ending with `.`: `:name "n"` if it has a name, the head, and `:- body` unless the
body is `true`. A head that starts with a declaration keyword is parenthesised. -/
def Clause.print (c : Clause) : String :=
  let name := match c.name? with
    | some n => ":name " ++ quoteString n ++ " "
    | none => ""
  let follow := match c.body with | .true => none | _ => some 1
  let head := c.head.fmt 2 follow
  let head := if declKeywords.contains (leadingIdent head) then paren head else head
  let body := match c.body with
    | .true => ""
    | b => " :- " ++ b.toTerm.fmt 2 none
  name ++ head ++ body ++ "."

/-- A program: its `accumulate` directives, `kind`, `type` and `pred` declarations, then its
clauses, one per line. -/
def Program.print (p : Program) : String :=
  let acc := p.accumulates.toList.map fun n =>
    "accumulate " ++ (if isIdentName n then n else quoteString n) ++ "."
  let kinds := p.kinds.toList.map fun (n, k) =>
    "kind " ++ declName n ++ " " ++ " -> ".intercalate (List.replicate (k + 1) "type") ++ "."
  let types := p.types.toList.map fun (n, ty) => "type " ++ declName n ++ " " ++ ty.toString ++ "."
  let preds := p.preds.toList.map fun s =>
    let args := s.args.toList.map fun a =>
      (match a.mode with | .i => "i:" | .o => "o:") ++ (match a.ty with
        | .arrow .. => "(" ++ a.ty.toString ++ ")"
        | _ => a.ty.toString)
    "pred " ++ declName s.name ++ (if args.isEmpty then "" else " " ++ ", ".intercalate args) ++ "."
  let clauses := p.clauses.toList.map Clause.print
  String.join ((acc ++ kinds ++ types ++ preds ++ clauses).map (· ++ "\n"))

end Elpi.Host.Ast

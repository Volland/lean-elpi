import Elpi.Core.Builtins
import Elpi.Host
import Elpi.Host.LF
import Elpi.Core.CHR
import Elpi.Core.Compact
import Elpi.Core.Constraints
import Elpi.Core.Index
import Elpi.Core.Machine
import Elpi.Core.Parser
import Elpi.Core.Store
import Elpi.Core.Term
import Elpi.Core.Typecheck
import Elpi.Core.Unify
import Elpi.LF.Check
import Elpi.LF.Erase
import Elpi.LF.Export
import Elpi.LF.Mode
import Elpi.LF.ProofTerm
import Elpi.LF.Strategy
import Elpi.LF.Total
import Elpi.Lean.Builtins
import Elpi.Lean.Commands
import Elpi.Lean.Derive
import Elpi.Lean.Interop
import Elpi.Lean.LFCommands
import Elpi.Lean.Libraries
import Elpi.Lean.Marshal
import Elpi.Lean.Quote
import Elpi.Lean.Reflect
import Elpi.Lean.Tactic
import Elpi.Runtime.Api
import Elpi.Runtime.Dsl
import Elpi.Solver.Registry
import Elpi.Std.Std

/-!
# LeanElpi

A Lean 4 port of the ELPI dialect of λProlog, inspired by the OCaml ELPI of Claudio
Sacerdoti Coen and Enrico Tassi. Architecture and
design: `tg.md/` (start at `tg.md/overview.md`); requirements: `openspec/changes/`.
-/

-- @lat: [[architecture#Module map]]

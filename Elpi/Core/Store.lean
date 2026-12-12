import Lean.Data.PersistentHashMap
import Lean.Data.PersistentArray
import Elpi.Core.Term
import Elpi.Core.Constraints

/-!
# Substitution store

The uvar substitution and the `Backtrackable` host-monad class. A `Store` behaves as a value
(a caller that keeps one never sees it change), but its bindings live in arrays that are
updated in place when the store is not shared, with an undo trail: a choice point keeps a
`checkpoint` and backtracking `undo`es to it. Persistent maps were measured to cost most of
the run time, because each choice point pinned the old version and every binding copied a
path of nodes.
-/

-- @lat: [[components#Persistent substitution]]

namespace Elpi

/-- Value of an unassigned slot in `Store.assign`. A goal term never contains a `cvar` (renaming
replaces them all), so the marker cannot be confused with a binding; keeping it in the array
instead of an `Option` saves one allocation per binding. -/
def unassigned : Term := .cvar 0 #[]

@[inline] def isUnassigned : Term → Bool
  | .cvar .. => true
  | _ => false

-- @tg: implements:: [[openspec:elpi-core-engine#Persistent store]]
structure Store where
  /-- Value of each unification variable, by index; `unassigned` while unassigned. Updated in
  place when the store is not shared; backtracking undoes the writes through `trail`. -/
  assign  : Array Term := #[]
  /-- Scope level ℓ of each variable, by index: its assignment may only mention levels `< ℓ`.
  Small numbers are stored unboxed, so creating a variable allocates nothing here. -/
  levels  : Array Nat := #[]
  /-- Source names of the variables that have one (most have none), by index. -/
  vnames  : Lean.PersistentHashMap Nat String := {}
  nextVar : Nat := 0
  /-- Indices of the variables assigned since the oldest live checkpoint, newest last. -/
  trail   : Array Nat := #[]
  /-- Assignments to variables below this index are trailed: a choice point or an attempt may
  have to undo them. Variables at or above it are discarded wholesale when it is undone. -/
  floor   : Nat := 0
  /-- In a checkpoint only: the length of `trail` when the checkpoint was taken. -/
  trailMark : Nat := 0
  cstore  : ConstraintStore := {}
  /-- Constraints woken by assignments, oldest last (id, variable). -/
  wakeQueue : List (Nat × UVarId) := []
  /-- Variables with an index below this are frozen (CHR matching and guards). -/
  protect : Nat := 0
  hooks : Array UnifHook := #[]
  /-- Constants (by index) that hooks treat as interpreted. -/
  interp : Array Nat := #[]
  /-- Print names (`X0`, `X1`, …) handed out so far to unassigned variables. -/
  names   : Lean.PersistentHashMap UVarId Nat := {}
  nameCount : Nat := 0
  /-- The last value `new_int` gave in this query. Backtracking does not undo it. -/
  newInt : Nat := 0
  deriving Inhabited

namespace Store

/-- Fresh unification variable at scope level `lvl`. -/
def fresh (s : Store) (lvl : Nat) (name? : Option String := none) : UVarId × Store :=
  let u := UVarId.mk s.nextVar
  let assign := s.assign
  let levels := s.levels
  let nv := s.nextVar
  -- release the store's own references so the arrays are updated in place when unshared
  let s := { s with assign := #[], levels := #[] }
  let vnames := match name? with | some n => s.vnames.insert nv n | none => s.vnames
  (u, { s with assign := assign.push unassigned, levels := levels.push lvl, nextVar := nv + 1, vnames })

@[inline] def levelOf (s : Store) (u : UVarId) : Nat := s.levels[u.idx]!

def nameOf (s : Store) (u : UVarId) : Option String :=
  if s.vnames.isEmpty then none else s.vnames.find? u.idx

/-- The value of `u`, or `unassigned` (test with `isUnassigned`): no `Option` is allocated. -/
@[inline] def get (s : Store) (u : UVarId) : Term :=
  if h : u.idx < s.assign.size then s.assign[u.idx] else unassigned

def lookup? (s : Store) (u : UVarId) : Option Term :=
  let v := s.get u
  if isUnassigned v then none else some v

/-- Assign `u := t`, where `t` is a closed term at `u`'s level. -/
def setAssign (s : Store) (u : UVarId) (t : Term) : Store :=
  let assign := s.assign
  let trail := s.trail
  let s := { s with assign := #[], trail := #[] }
  let trail := if u.idx < s.floor then trail.push u.idx else trail
  -- no constraint is suspended at all in most runs: skip the wake index then
  if s.cstore.nextId == 0 then { s with assign := assign.set! u.idx t, trail }
  else
    let woken := s.cstore.wake u
    let wq := woken.foldl (init := s.wakeQueue) fun q id => (id, u) :: q
    { s with assign := assign.set! u.idx t, trail, wakeQueue := wq }

def isAssigned (s : Store) (u : UVarId) : Bool := !isUnassigned (s.get u)

/-! ### Checkpoints and undo

A choice point does not keep the store: it keeps a `checkpoint`, which drops the large arrays
and records the trail length, the variable count and the persistent fields (constraints, wake
queue, names). `undo` brings the live store back to a checkpoint by resetting the trailed
variables and truncating the arrays. -/

/-- Snapshot for backtracking: all small fields, none of the arrays. -/
def checkpoint (s : Store) : Store :=
  { s with assign := #[], levels := #[], trail := #[], trailMark := s.trail.size }

/-- Start recording every assignment to an existing variable (a choice point or an attempt
that may fail is about to begin). Take the `checkpoint` first. -/
def track (s : Store) : Store := { s with floor := s.nextVar }

private partial def undoTrail (assign : Array Term) (trail : Array Nat) (mark : Nat) :
    Array Term × Array Nat :=
  if trail.size ≤ mark then (assign, trail) else
  let i := trail.back!
  let assign := if i < assign.size then assign.set! i unassigned else assign
  undoTrail assign trail.pop mark

/-- Undo everything done to `cur` since the checkpoint `m` was taken from it. -/
def undo (cur : Store) (m : Store) : Store :=
  let assign := cur.assign
  let levels := cur.levels
  let trail := cur.trail
  -- `cur` is dead from here on, so the arrays are unshared whenever `cur` was
  let (assign, trail) := undoTrail assign trail m.trailMark
  -- the `new_int` counter only grows, as in the oracle
  { m with assign := assign.shrink m.nextVar, levels := levels.shrink m.nextVar, trail, newInt := cur.newInt }

/-- `settle` to a trail length `mark` and an enclosing floor `floor`. -/
def settleAt (s : Store) (mark floor : Nat) : Store :=
  if s.trail.size ≤ mark then { s with floor } else
  let trail := s.trail
  let s := { s with trail := #[] }
  let trail :=
    if floor == 0 then trail.shrink mark
    else Id.run do
      let mut trail := trail
      let mut w := mark
      for j in [mark:trail.size] do
        let i := trail[j]!
        if i < floor then
          trail := trail.set! w i
          w := w + 1
      return trail.shrink w
  { s with trail, floor }

/-- An attempt that began with `checkpoint` `m` succeeded without leaving a choice point:
drop its trail entries except those an enclosing choice point (floor `m.floor`) still needs. -/
def settle (s : Store) (m : Store) : Store := s.settleAt m.trailMark m.floor

/-! ### Marks

An attempt that may fail (a candidate clause, a builtin answer, an inversion step) changes
only the arrays, the variable count, the floor, the constraints, the wake queue and the
variable names. A `Mark` records just those, so that a failed attempt is undone without the
allocation of a whole `checkpoint` (the mark is inlined away); `Mark.checkpoint` builds the
checkpoint when a choice point is actually pushed. -/

structure Mark where
  nextVar : Nat
  trailMark : Nat
  floor : Nat
  cstore : ConstraintStore
  wakeQueue : List (Nat × UVarId)
  vnames : Lean.PersistentHashMap Nat String
  deriving Inhabited

/-- Not inlined on purpose: inlined, its projections can be moved past the attempt to where the
mark is used, which keeps the old store alive and makes every update copy its arrays. -/
@[noinline] def mark (s : Store) : Mark :=
  ⟨s.nextVar, s.trail.size, s.floor, s.cstore, s.wakeQueue, s.vnames⟩

/-- `mark`, inlined: only for an attempt that uses the mark on every path, so that nothing can
move its projections past the attempt. -/
@[inline] def markNow (s : Store) : Mark :=
  ⟨s.nextVar, s.trail.size, s.floor, s.cstore, s.wakeQueue, s.vnames⟩

/-- `undo` to a mark: the fields not in the mark are those no attempt changes. -/
@[inline] def undoMark (cur : Store) (m : Mark) : Store :=
  let assign := cur.assign
  let levels := cur.levels
  let trail := cur.trail
  let cur := { cur with assign := #[], levels := #[], trail := #[] }
  let (assign, trail) := undoTrail assign trail m.trailMark
  { cur with assign := assign.shrink m.nextVar, levels := levels.shrink m.nextVar, trail,
             nextVar := m.nextVar, floor := m.floor, cstore := m.cstore, wakeQueue := m.wakeQueue,
             vnames := m.vnames }

@[inline] def settleMark (s : Store) (m : Mark) : Store := s.settleAt m.trailMark m.floor

/-- The checkpoint the mark stands for, given the store `s` of the attempt that began there. -/
def Mark.checkpoint (m : Mark) (s : Store) : Store :=
  { s with assign := #[], levels := #[], trail := #[], trailMark := m.trailMark, nextVar := m.nextVar,
           floor := m.floor, cstore := m.cstore, wakeQueue := m.wakeQueue, vnames := m.vnames }

/-- Dereference the head of `t` at depth `d`: replace an assigned `uvar` by its value
applied to its spine (β-reducing), repeatedly. Arguments are not normalised. -/
partial def deref (s : Store) (t : Term) (d : Nat) : Term :=
  match t with
  | .uvar u args =>
    let v := s.get u
    if isUnassigned v then t else
    -- relocate from the variable's level while β-reducing, in one pass
    deref s (Term.applyAtFrom v (s.levelOf u) args d) d
  | _ => t

/-- Fully normalise `t` at depth `d`: dereference every assigned variable. -/
partial def zonk (s : Store) (t : Term) (d : Nat) : Term :=
  let t := deref s t d
  match t with
  | .app h as => Term.updApp t h as (zonk s h d) (as.mapMono (zonk s · d))
  | .lam b => Term.updLam t b (zonk s b (d + 1))
  | .uvar u as => Term.updUVar t u as (as.mapMono (zonk s · d))
  | .cvar i as => Term.updCVar t i as (as.mapMono (zonk s · d))
  | t => t

end Store

/-- Host monad state snapshots, complementing the persistent store. -/
-- @tg: implements:: [[openspec:elpi-core-engine#Monad-generic engine]]
class Backtrackable (m : Type → Type) (σ : outParam Type) where
  save    : m σ
  restore : σ → m Unit

instance : Backtrackable Id Unit := ⟨pure (), fun _ => pure ()⟩
instance {ρ : Type} : Backtrackable (StateM ρ) ρ := ⟨get, set⟩
instance : Backtrackable IO Unit := ⟨pure (), fun _ => pure ()⟩

end Elpi

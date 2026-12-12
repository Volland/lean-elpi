import Std.Data.HashSet
import Elpi.Core.Store

/-!
# Store compaction

A copying collector for unification variables. The store's arrays keep every variable ever
created, and the term it was bound to, so a long deterministic run grows without bound even
when no goal can reach most of them. `Store.compact` renumbers the variables of a region
`[lo, nextVar)` that the given roots reach (directly or through the values of reached
variables), in the order they are reached, and drops the others with their values.

Variables below `lo` keep their numbers. The caller picks `lo` at or above the newest choice
point's variable count, so backtracking (which truncates the arrays to that count) never sees
a renumbered variable; the values of variables below `lo` that were bound since then (the trail
from `trailFrom`, or every variable below `lo` when there is no choice point) are rewritten as
roots.
-/

-- @lat: [[components#Store compaction]]

namespace Elpi

namespace Compact

/-- Collector state: the forwarding table of the region and the reached variables in order. -/
structure St where
  lo : Nat
  /-- For each region variable (index minus `lo`): its new index plus one, or `0` if not reached. -/
  map : Array Nat
  /-- Old indices of the reached region variables; the new index of `order[k]` is `lo + k`. -/
  order : Array Nat := #[]
  /-- Nodes visited, to pace the next collection. -/
  work : Nat := 0

/-- The new number of region variable `u` (`u ≥ lo`), reaching it if needed. The arrays are
taken out of the state before they are updated, so that they are updated in place. -/
@[inline] def forward (u : Nat) (st : St) : Nat × St :=
  let k := u - st.lo
  let m := st.map[k]!
  if m != 0 then (m - 1, st) else
  let j := st.lo + st.order.size
  let map := st.map
  let order := st.order
  let st := { st with map := #[], order := #[] }
  (j, { st with map := map.set! k (j + 1), order := order.push u })

mutual
/-- Renumber the region variables of `t`. Subterms without any are returned as they are. -/
partial def rw (t : Term) (st : St) : Term × St :=
  let st := { st with work := st.work + 1 }
  match t with
  | .uvar u as =>
    let (as', st) := rwArr as 0 as st
    if u.idx < st.lo then (Term.updUVar t u as as', st)
    else
      let (j, st) := forward u.idx st
      (.uvar ⟨j⟩ as', st)
  | .app h as =>
    let (as', st) := rwArr as 0 as st
    (Term.updApp t h as h as', st)
  | .lam b =>
    let (b', st) := rw b st
    (Term.updLam t b b', st)
  | .cvar i as =>
    let (as', st) := rwArr as 0 as st
    (Term.updCVar t i as as', st)
  | _ => (t, st)

/-- `rw` on each element of `as` from `i`; `out` starts as `as` and is copied on the first change. -/
partial def rwArr (as : Array Term) (i : Nat) (out : Array Term) (st : St) : Array Term × St :=
  if h : i < as.size then
    let x := as[i]
    let (x', st) := rw x st
    let out := if Term.sameRef x x' then out else out.set! i x'
    rwArr as (i + 1) out st
  else (out, st)
end

/-- Does `t` mention a variable numbered `lo` or above (as written, values not followed)? -/
partial def mentionsFrom (lo : Nat) (t : Term) : Bool :=
  match t with
  | .uvar u as => u.idx ≥ lo || as.any (mentionsFrom lo)
  | .app _ as | .cvar _ as => as.any (mentionsFrom lo)
  | .lam b => mentionsFrom lo b
  | _ => false

end Compact

namespace Store

open Compact in
/-- Compact the variables `[lo, nextVar)` reachable from `roots` (see the module comment).
`noChoice`: there is no choice point, so every assigned variable below `lo` is a root and the
trail is dropped; otherwise the variables on the trail from `trailFrom` are. Returns the store,
the rewritten roots (same order) and the work done. -/
def compact (s : Store) (lo : Nat) (roots : Array Term) (trailFrom : Nat) (noChoice : Bool) :
    Store × Array Term × Nat := Id.run do
  let mut st : St := { lo, map := Array.replicate (s.nextVar - lo) 0 }
  let mut roots := roots
  for i in [0:roots.size] do
    let (r, st') := rw roots[i]! st
    st := st'
    roots := roots.set! i r
  -- variables below `lo` bound since the newest choice point
  let mut below : Array (Nat × Term) := #[]
  if noChoice then
    for i in [0:lo] do
      let v := s.assign[i]!
      if !isUnassigned v then
        let (v', st') := rw v st
        st := st'
        if !Term.sameRef v v' then below := below.push (i, v')
  else
    let mut seen : Std.HashSet Nat := {}
    for j in [trailFrom:s.trail.size] do
      let i := s.trail[j]!
      if i < lo && !seen.contains i then
        seen := seen.insert i
        let v := s.assign[i]!
        if !isUnassigned v then
          let (v', st') := rw v st
          st := st'
          if !Term.sameRef v v' then below := below.push (i, v')
  -- the reached region variables, breadth first: their values may reach more
  let mut vals : Array Term := #[]
  let mut lvls : Array Nat := #[]
  let mut k := 0
  while k < st.order.size do
    let old := st.order[k]!
    let v := s.assign[old]!
    lvls := lvls.push s.levels[old]!
    if isUnassigned v then vals := vals.push unassigned
    else
      let (v', st') := rw v st
      st := st'
      vals := vals.push v'
    k := k + 1
  let map := st.map
  let remap (u : Nat) : Option Nat :=
    if u < lo then some u else
    let m := map[u - lo]!
    if m == 0 then none else some (m - 1)
  let vnames := if s.vnames.isEmpty then s.vnames else
    s.vnames.foldl (init := {}) fun acc u n =>
      match remap u with | some u' => acc.insert u' n | none => acc
  let names := if s.names.isEmpty then s.names else
    s.names.foldl (init := {}) fun acc u n =>
      match remap u.idx with | some u' => acc.insert ⟨u'⟩ n | none => acc
  -- release the store's arrays before changing them, so they are updated in place
  let assign := s.assign
  let levels := s.levels
  let s := { s with assign := #[], levels := #[] }
  let mut asg := assign.shrink lo
  for (i, v) in below do
    asg := asg.set! i v
  let assign := asg ++ vals
  let levels := levels.shrink lo ++ lvls
  let s := { s with assign, levels, nextVar := lo + st.order.size, vnames, names }
  let s := if noChoice then { s with trail := #[], floor := 0 } else s
  return (s, roots, st.work + st.order.size)

end Store

end Elpi

module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Input
public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# A constant number of permutation lists for the core walk

Two short lists encode an intermediate state. At a terminal state
the transition is the identity. Consequently the loop can use the
known square bound without storing a terminal matrix list inside
each intermediate record.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

open GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)

abbrev State (q : Jobs.Transport.Query) := q.A.CoreSearch

def start (q : Jobs.Transport.Query) : State q :=
  CoreSearch.initial q.A q.A.denominator q.A.denominator_eq

def step (q : Jobs.Transport.Query) (s : State q) : State q :=
  match s.round with
  | .inl _ => s
  | .inr u => u.val

def code (q : Jobs.Transport.Query) : q.A.PreparedTest → Bits
  | .inl l => Codec.nat.put 0 ++ (Codec.permutation q.n).list.put (generators q l)
  | .inr r => Codec.nat.put 1 ++ Codec.nat.list.list.list.put (matrices q r)

def emit (q : Jobs.Transport.Query) (s : State q) : Bits :=
  match s.round with
  | .inl z => code q z
  | .inr _ => []

abbrev stages (q : Jobs.Transport.Query) := q.n ^ 2 + 1

theorem stable (q : Jobs.Transport.Query) (m : ℕ) (s : State q)
    (h : Nat.log 2 s.E.index < m) :
    emit q ((step q)^[m] s) = code q (CoreSearch.walk m s h) := by
  induction m generalizing s with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    rw [CoreSearch.walk]
    cases he : s.round with
    | inl z =>
      have fix : step q s = s := by rw [step,he]
      rw [Function.iterate_fixed fix,emit,he]
    | inr v =>
      have go : step q s = v.val := by rw [step,he]
      rw [Function.iterate_succ_apply,go]
      exact ih v.val _

theorem final_eq (q : Jobs.Transport.Query) :
    emit q ((step q)^[stages q] (start q)) = code q q.A.findCore :=
  stable q (stages q) (start q) (Nat.lt_succ_of_le (start q).height)

abbrev listWord (q : Jobs.Transport.Query) (l : List q.N.G) :=
  (Codec.permutation q.n).list.put (l.map (cover q.N))

def packet (q : Jobs.Transport.Query) (s : State q) :=
  listWord q s.rows.gens ++ listWord q s.base.gens

abbrev limit (q : Jobs.Transport.Query) := Atom.Probe.space q.n (q.n ^ 2)

theorem short (q : Jobs.Transport.Query) (s : State q) :
    (packet q s).length ≤ limit q + limit q := by
  rw [packet,List.length_append]
  apply Nat.add_le_add
  · apply Atom.Probe.list_size
    rw [List.length_map]
    exact s.rows.short
  · apply Atom.Probe.list_size
    rw [List.length_map]
    exact s.base.short

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM


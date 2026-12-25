module

public import Isomorphism.LogSquared.ReplayRAM.Engine

@[expose] public section

/-! # Distinguish local instructions from recursive children -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

/-- Only the recursive calls become stack edges. -/
structure Event where
  inner : Bool
  q : Bits
  r : Bits

namespace Event

def code (z : Event) : Bits × Bits := (z.inner :: z.q,z.r)

def calls (l : List Event) : Script :=
  l.filterMap fun z => if z.inner then none else some (z.q,z.r)

theorem local_eq (q r : Bits) (l : List Event) :
    calls (⟨true,q,r⟩ :: l) = calls l := rfl

theorem child_eq (q r : Bits) (l : List Event) :
    calls (⟨false,q,r⟩ :: l) = (q,r) :: calls l := rfl

end Event

structure Trace where
  d : ℕ
  body : Bits
  events : List Event
  answer : Bits

namespace Trace

variable (x : Trace)

def full : Deck := ⟨x.d,x.body,x.events.map Event.code,x.answer⟩
def outer : Deck := ⟨x.d,x.body,Event.calls x.events,x.answer⟩
def saved (pre : List Event) := x.full.saved (pre.map Event.code)

def signal (pre : List Event) : List Event → Bits
  | [] => false :: false :: x.answer
  | ⟨true,q,_⟩ :: _ => true :: (Driver.frame (x.saved pre) ++ header x.d q)
  | ⟨false,q,_⟩ :: _ => false :: true :: (Driver.frame (x.saved pre) ++ header x.d q)

structure Mark (ok : Trace → Prop) where
  x : Trace
  valid : ok x
  pre : List Event
  rem : List Event
  split : pre ++ rem = x.events

theorem split {p l : List Event} (h : p ++ l = x.events) :
    p.map Event.code ++ l.map Event.code = x.full.log := by
  rw [← List.map_append,h]; rfl

theorem storage {p l : List Event} (h : p ++ l = x.events) :
    (x.saved p).length + 1 ≤ x.full.space :=
  x.full.storage (x.split h)

end Trace

end GI.LogSquared.Replay
end

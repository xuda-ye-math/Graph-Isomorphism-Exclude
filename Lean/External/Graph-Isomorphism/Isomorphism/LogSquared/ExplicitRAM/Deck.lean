module

public import Isomorphism.LogSquared.ExplicitRAM.Match
public import Isomorphism.LogSquared.Feedback.Tape

@[expose] public section

/-!
# Realizing the matcher as a replayable family

The semantic data in a transcript are used to justify the next event.
Only the input packet and replies to previous calls occur in the
registers of the controller.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

open GI.LogSquared.Feedback

variable (main : GI.CFSG)

namespace Transcript

def deck (x : Transcript) : Deck where
  d := x.d
  body := x.tail
  log := x.script main
  answer := x.answer main

theorem available : Deck.Available (fun y => ∃ x, deck main x = y) := by
  intro α Γ z h hw
  choose t ht using h
  have eq : z = fun i => (t i).deck main := funext fun i => (ht i).symm
  subst z
  exact execute (x := t) main hw

end Transcript

structure Job extends Instance where
  hd : 5 ≤ d
  bound : GammaHat d C.denote
  f : Matching.Replies d
  good : ∀ j : Internal d, j.Good (f j)

namespace Job

variable (x : Job)

def N := size x.d x.C x.q

def session : Transcript where
  d := x.d
  m := x.m
  C := x.C
  t := (prepare x.q).item
  hd := x.hd
  bound := x.bound
  visible := (prepare x.q).visible
  f := x.f
  good := x.good

def deck := x.session.deck main

def requests := (play main x.hd x.bound x.q).requests x.f

def solution := (play main x.hd x.bound x.q).run x.f

theorem complete : Complete x.C x.q.solutions (x.solution main) :=
  play_correct main x.hd x.bound x.q x.f (fun j _ => x.good j)

theorem log_eq : (x.deck main).log = (x.requests main).map x.session.exchange := rfl

theorem body_eq : CoreRAM.header x.d (x.deck main).body = x.after := rfl

theorem answer_eq : (x.deck main).answer = output x.C (x.solution main) := rfl

end Job

end GI.LogSquared.Explicit.Wire
end

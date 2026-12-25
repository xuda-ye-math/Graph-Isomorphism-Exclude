module

public import GIReduce.Bound.LogSquared.Wide.TrackBound
public import GIReduce.Bound.LogSquared.Wide.Fragment
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Branch

@[expose] public section

/-!
# Recursive addresses for polynomially bounded paths

The starting job may be long. Each later ordinary request has
a compressed presentation and a witnessed edge from its parent.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {R : Frame j} {e : ℕ} {v : Internal d}

structure Ticket (R : Frame j) (e : ℕ) where
  job : Internal d
  frame : Frame job
  exact : frame.Exact
  positive : 0 < frame.taskMass
  compact : job.measure ≤ j.measure ∨ job.Compact
  reached : Reaches R e (ordinary frame)

namespace Ticket

def initial (R : Frame j) (he : R.Exact) (hm : 0 < R.taskMass) : Ticket R e :=
  ⟨j,R,he,hm,.inl le_rfl,.start⟩

def resume {x : State} (h : Reaches R e x) (F : Frame v) (he : F.Exact)
    (hm : 0 < F.taskMass) (hc : v.Compact)
    (s : Edge d (weight d e) x (ordinary F)) : Ticket R e :=
  ⟨v,F,he,hm,.inr hc,.extend h s⟩

end Ticket

def regular (R : Frame j) (e : ℕ) : Tariff.Auxiliary where
  Job := Ticket R e
  Reply y := y.job.Reply
  Good y := y.job.Good
  label y := y.frame.taskLabel
  mass y := y.frame.taskMass
  positive y := by exact_mod_cast y.positive

abbrev allJobs (R : Frame j) (e : ℕ) (X : Tariff.Auxiliary.{i}) := (regular R e).sum X

abbrev family (R : Frame j) (e : ℕ) (X : Tariff.Auxiliary.{i}) := (allJobs R e X).branch

variable {X : Tariff.Auxiliary.{i}}

abbrev Respond (R : Frame j) (e : ℕ) (X : Tariff.Auxiliary.{i})
    (c : Rules) (w u : ℕ) (z : Ticket R e ⊕ X.Job) :=
  (family R e X).Calls (reply (F := R) (c := c) (w := w) (u := u)) z

def auxiliary (z : Ticket R e ⊕ X.Job) : X.Ports (family R e X) z :=
  ((regular R e).inr X).restrict ((allJobs R e X).access z)

def returnPort (z : Ticket R e ⊕ X.Job) (y : Ticket R e)
    (hs : Label.Step y.frame.taskLabel ((family R e X).label z)) :
    (family R e X).Port z y.job.Reply y.job.Good y.frame.taskMass where
  child := ⟨Sum.inl y,hs⟩
  result := rfl
  sound := fun _ h => h
  small := le_rfl

def descend (y : Ticket R e) (X : Tariff.Auxiliary.{i}) (H : Frame v)
    (he : H.Exact) (hm : 0 < H.taskMass) (hc : v.Compact)
    (s : Edge d (weight d e) (ordinary y.frame) (ordinary H)) :
    (family R e X).Port (Sum.inl y) v.Reply v.Good H.taskMass :=
  returnPort _ (Ticket.resume y.reached H he hm hc s) s.step

end Track
end GI.LogSquared.Wide
end

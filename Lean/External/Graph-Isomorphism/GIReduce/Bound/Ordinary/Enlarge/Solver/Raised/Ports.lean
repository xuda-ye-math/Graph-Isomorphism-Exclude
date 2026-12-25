module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Controller
public import GIReduce.Bound.Ordinary.Nonprincipal.Inclusion

@[expose] public section

/-!
# Ports for both directions of mixed recursion

The family contains positive ordinary jobs and an arbitrary
typed auxiliary family. A legal return from a preliminary or
homogeneous job uses a proof of the same structural step as a
direct ordinary request, with no rank asserted as a hypothesis.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

namespace Plan

universe i

variable (t : Plan) {hd : 5 ≤ d} {k : ℕ}


universe v

variable {t} {X : Tariff.Auxiliary.{i}} {Y : Tariff.Auxiliary.{v}}
    (z : Node R t X)

def auxiliary : X.Ports (family R t X) z := fun y _ hm hs =>
  { child := ⟨Node.extra y,hs⟩
    result := rfl
    sound := fun _ h => h
    small := hm }

def included (inc : Y.Inclusion X) : Y.Ports (family R t X) z :=
  inc.restrict (auxiliary z)

def returnPort (y : t.Place R) (hs : Label.Step y.frame.taskLabel z.label) :
    (family R t X).Port z y.job.Reply y.job.Good y.frame.taskMass where
  child := ⟨Node.ordinary y,hs⟩
  result := rfl
  sound := fun _ h => h
  small := le_rfl

def Place.childPort (y : t.Place R) (H : Frame u) (h : y.frame.OrdinaryEdge H t.a) :
    (family R t X).Port (Node.ordinary y) u.Reply u.Good H.taskMass :=
  returnPort _ (y.descend H h) h.step

end Plan

end Raised

end GI.Faithful.Ordinary.Frame

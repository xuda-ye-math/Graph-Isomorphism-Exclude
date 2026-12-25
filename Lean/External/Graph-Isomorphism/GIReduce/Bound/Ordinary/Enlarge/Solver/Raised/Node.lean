module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Place

@[expose] public section

/-!
# Mixed nodes permitting extensions of the current top

A regular task is a concrete ordinary frame with positive mass
and a valid scope. Auxiliary tasks have their own presentations,
answers and labels. A recursive call in either direction is legal
precisely when the child label satisfies the structural step.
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


variable {t}

inductive Node (R : Frame j) (t : Plan) (X : Tariff.Auxiliary.{i}) where
  | ordinary (y : t.Place R)
  | extra (z : X.Job)

namespace Node

variable {X : Tariff.Auxiliary.{i}}

abbrev Reply : Node R t X → Type
  | .ordinary y => y.job.Reply
  | .extra z => X.Reply z

def Good : ∀ y : Node R t X, y.Reply → Prop
  | .ordinary y => y.job.Good
  | .extra z => X.Good z

def label : Node R t X → Label
  | .ordinary y => y.frame.taskLabel
  | .extra z => X.label z

def mass : Node R t X → ℝ
  | .ordinary y => y.frame.taskMass
  | .extra z => X.mass z

theorem positive : ∀ y : Node R t X, 1 ≤ y.mass
  | .ordinary y => by
    change (1:ℝ) ≤ (y.frame.taskMass:ℝ)
    exact_mod_cast y.positive
  | .extra z => X.positive z

end Node

def family (R : Frame j) (t : Plan) (X : Tariff.Auxiliary.{i}) : Branch where
  Node := Node R t X
  Child y := {z : Node R t X // Label.Step z.label y.label}
  next _ q := q.val
  Reply := Node.Reply
  Good := Node.Good
  label := Node.label
  mass := Node.mass
  positive := Node.positive
  step _ q := q.property

variable (S : t.Services hd k) (X : Tariff.Auxiliary.{i})

def Services.ports (y : t.Place R) :
    OrdinaryPorts (family R t X) (Node.ordinary y) y.frame y.exact hd where
  send z :=
    { child := ⟨Node.ordinary (y.transfer S z),z.step S.models S.estimates⟩
      result := rfl
      sound := fun _ h => h
      small := le_rfl }

end Plan

end Raised

end GI.Faithful.Ordinary.Frame

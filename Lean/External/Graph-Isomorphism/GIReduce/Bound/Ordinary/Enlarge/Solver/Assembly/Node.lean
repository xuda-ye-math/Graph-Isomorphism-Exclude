module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Assembly.Anchor

@[expose] public section

/-!
# A mixed task family with typed ordinary children

A regular task is a concrete ordinary frame with positive mass
and a valid scope. Auxiliary tasks have their own presentations,
answers and labels. A recursive call in either direction is legal
precisely when the child label satisfies the structural step.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Tariff

open GI.Bound GI.Tasks GI.Faithful.Inflated

universe i

variable {d k : ℕ} {j : Internal d} {R : Frame j} {t : Tariff} {hd : 5 ≤ d}


structure Auxiliary where
  Job : Type i
  Reply : Job → Type
  Good : ∀ y, Reply y → Prop
  label : Job → Label
  mass : Job → ℝ
  positive : ∀ y, 1 ≤ mass y

inductive Node (R : Frame j) (t : Tariff) (X : Auxiliary.{i}) where
  | ordinary (y : t.Place R)
  | extra (z : X.Job)

namespace Node

variable {X : Auxiliary.{i}}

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

def family (R : Frame j) (t : Tariff) (X : Auxiliary.{i}) : Branch where
  Node := Node R t X
  Child y := {z : Node R t X // Label.Step z.label y.label}
  next _ q := q.val
  Reply := Node.Reply
  Good := Node.Good
  label := Node.label
  mass := Node.mass
  positive := Node.positive
  step _ q := q.property

variable (S : t.Services hd k) (X : Auxiliary.{i})

def Services.ports (y : t.Place R) :
    OrdinaryPorts (family R t X) (Node.ordinary y) y.frame y.exact hd where
  send z :=
    { child := ⟨Node.ordinary (y.transfer S z),z.step S.models S.estimates⟩
      result := rfl
      sound := fun _ h => h
      small := le_rfl }

end GI.Faithful.Ordinary.Frame.Tariff

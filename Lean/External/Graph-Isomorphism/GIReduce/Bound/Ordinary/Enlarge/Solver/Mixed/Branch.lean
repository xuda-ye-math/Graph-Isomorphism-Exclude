module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Ticket
public import GIReduce.Bound.Ordinary.Nonprincipal.Sum

@[expose] public section

/-!
# A recursive family restricted to reached tasks

The ordinary summand consists of reached tickets. The other
summand can itself be a sum of several independently developed
auxiliary presentations. Both use the same recursive addresses.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Tariff.Auxiliary

open GI.Tasks

universe i

variable (A : Auxiliary.{i})

def branch : Branch where
  Node := A.Job
  Child y := {z : A.Job // Label.Step (A.label z) (A.label y)}
  next _ q := q.val
  Reply := A.Reply
  Good := A.Good
  label := A.label
  mass := A.mass
  positive := A.positive
  step _ q := q.property

def access (y : A.Job) : A.Ports A.branch y := fun z _ hm hs =>
  { child := ⟨z,hs⟩
    result := rfl
    sound := fun _ h => h
    small := hm }

end GI.Faithful.Ordinary.Frame.Tariff.Auxiliary

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

universe i v

def regular (R : Frame j) (e : ℕ) : Tariff.Auxiliary where
  Job := Ticket R e
  Reply y := y.job.Reply
  Good y := y.job.Good
  label y := y.frame.taskLabel
  mass y := y.frame.taskMass
  positive y := by exact_mod_cast y.positive

abbrev allJobs (R : Frame j) (e : ℕ) (X : Tariff.Auxiliary.{i}) := (regular R e).sum X

abbrev family (R : Frame j) (e : ℕ) (X : Tariff.Auxiliary.{i}) := (allJobs R e X).branch

variable {X : Tariff.Auxiliary.{i}} {Y : Tariff.Auxiliary.{v}}
    {t : Raised.Plan} {hd : 5 ≤ d} {k : ℕ}

abbrev Respond (R : Frame j) (t : Raised.Plan) (e : ℕ) (X : Tariff.Auxiliary.{i})
    (z : Ticket R e ⊕ X.Job) :=
  (family R e X).Calls (fun y : R.Request t.rules => y.val.Reply) z

def auxiliary (z : Ticket R e ⊕ X.Job) : X.Ports (family R e X) z :=
  ((regular R e).inr X).restrict ((allJobs R e X).access z)

def included (z : Ticket R e ⊕ X.Job) (inc : Y.Inclusion X) : Y.Ports (family R e X) z :=
  inc.restrict (auxiliary z)

def returnPort (z : Ticket R e ⊕ X.Job) (y : Ticket R e)
    (hs : Label.Step y.frame.taskLabel ((family R e X).label z)) :
    (family R e X).Port z y.job.Reply y.job.Good y.frame.taskMass where
  child := ⟨Sum.inl y,hs⟩
  result := rfl
  sound := fun _ h => h
  small := le_rfl

namespace Ticket

variable (y : Ticket R e) (price : Budget t e)

def childPort (X : Tariff.Auxiliary.{i}) (F : Frame u)
    (h : y.frame.OrdinaryEdge F t.a) :
    (family R e X).Port (Sum.inl y) u.Reply u.Good F.taskMass :=
  returnPort _ (y.descend price F h) h.step

def ports (S : t.Services hd k) (X : Tariff.Auxiliary.{i}) :
    OrdinaryPorts (family R e X) (Sum.inl y) y.frame y.exact hd where
  send z := y.childPort price X z.frame (z.edge S.order S.models S.estimates)

end Ticket

end Mixed

end GI.Faithful.Ordinary.Frame

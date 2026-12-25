module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Attachment
public import GIReduce.Vector.Homogeneous.Quartic.Split.Relations

public import GIReduce.Bound.LogSquared.VectorEntry.Children

@[expose] public section

/-!
# An attached preliminary question with bounded inputs even for invalid replies
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure FullAttachment (R : Frame j) (e : ℕ) where
  parent : Child R e
  labels : Type
  [finite : Fintype labels]
  [dec : DecidableEq labels]
  many : 2 ≤ Fintype.card labels
  system : Split.System parent.problem.linear parent.problem.top.ker labels
  primitive : system.τ.Primitive
  base : labels
  reached : Track.Reaches R e (parent.problem.attachmentFull system base)
  cells : labels → labels → parent.frame.Clipped
  relations : List (parent.problem.fix system base)
  short : relations.length ≤ Nat.card parent.points * Nat.card parent.points

attribute [instance] FullAttachment.finite FullAttachment.dec

namespace FullAttachment

variable (a : FullAttachment R e)

def gate := a.parent.problem.ExactCells a.system a.parent.pair a.cells ∧
  listGroup a.relations = (a.parent.problem.jointCover a.system a.base).ker

def Good (r : a.parent.frame.Raw) := a.gate → a.parent.pair.Good r

abbrev profile := a.parent.problem.attachmentFull a.system a.base

theorem mass_eq : a.profile.mass = a.parent.problem.profile.mass :=
  a.parent.problem.attachmentFull_mass a.system a.base

end FullAttachment

def fullAttachments (R : Frame j) (e : ℕ) : Tariff.Auxiliary.{1} where
  Job := FullAttachment R e
  Reply a := a.parent.frame.Raw
  Good a := a.Good
  label a := a.profile.label
  mass a := a.profile.mass
  positive a := by
    rw [a.mass_eq]
    exact (vectors R e).positive a.parent

variable (inc : (fullAttachments R e).Inclusion X) (z : (Track.family R e X).Node)
    (a : FullAttachment R e) (hs : Label.Step a.profile.label ((Track.family R e X).label z))

def fullAttachPort : (Track.family R e X).Port z a.parent.frame.Raw a.Good a.profile.mass :=
  inc.restrict (Track.auxiliary z) a a.profile.mass le_rfl hs

theorem fullAttachKind :
    ((Track.family R e X).label ((Track.family R e X).next z (fullAttachPort inc z a hs).child)).kind =
      .preliminary := by
  change (X.label (inc.place a)).kind = _
  exact congrArg Label.kind (inc.label a)

end GI.LogSquared.Wide.VectorEntry
end

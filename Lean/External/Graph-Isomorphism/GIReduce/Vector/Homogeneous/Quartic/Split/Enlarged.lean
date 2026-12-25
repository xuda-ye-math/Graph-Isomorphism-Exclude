module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Attachment
public import GIReduce.Vector.Homogeneous.Quartic.Split.Relations

@[expose] public section

/-!
# The synchronized preliminary job at the full stabilizer image

The table and the extra denominator probe are both bounded for arbitrary
replies. The job makes a semantic promise once both inputs are correct.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}}

structure FullAttachment (R : Frame j) (t : Raised.Plan) (e : ℕ) where
  parent : Child R t e
  labels : Type
  [finite : Fintype labels]
  [dec : DecidableEq labels]
  many : 2 ≤ Fintype.card labels
  system : Split.System parent.problem.linear parent.problem.top.ker labels
  primitive : system.τ.Primitive
  base : labels
  reached : Mixed.Reached R e (parent.problem.attachmentFull system base)
  cells : labels → labels → parent.frame.Clipped
  relations : List (parent.problem.fix system base)
  short : relations.length ≤ Nat.card parent.points * Nat.card parent.points

attribute [instance] FullAttachment.finite FullAttachment.dec

namespace FullAttachment

variable (a : FullAttachment R t e)

def gate := a.parent.problem.ExactCells a.system a.parent.pair a.cells ∧
  listGroup a.relations = (a.parent.problem.jointCover a.system a.base).ker

def Good (r : a.parent.frame.Raw) := a.gate → a.parent.pair.Good r

abbrev profile := a.parent.problem.attachmentFull a.system a.base

theorem mass_eq : a.profile.mass = a.parent.problem.profile.mass :=
  a.parent.problem.attachmentFull_mass a.system a.base

end FullAttachment

def fullAttachments (R : Frame j) (t : Raised.Plan) (e : ℕ) : Tariff.Auxiliary.{1} where
  Job := FullAttachment R t e
  Reply a := a.parent.frame.Raw
  Good a := a.Good
  label a := a.profile.label
  mass a := a.profile.mass
  positive a := by
    rw [a.mass_eq]
    exact (vectors R t e).positive a.parent

variable (inc : (fullAttachments R t e).Inclusion X) (z : (Mixed.family R e X).Node)
    (a : FullAttachment R t e) (hs : Label.Step a.profile.label ((Mixed.family R e X).label z))

def fullAttachPort : (Mixed.family R e X).Port z a.parent.frame.Raw a.Good a.profile.mass :=
  Mixed.included z inc a a.profile.mass le_rfl hs

theorem fullAttachKind :
    ((Mixed.family R e X).label ((Mixed.family R e X).next z (fullAttachPort inc z a hs).child)).kind =
      .preliminary := by
  change (X.label (inc.place a)).kind = _
  exact congrArg Label.kind (inc.label a)

end GI.Faithful.Ordinary.Frame.Quartic

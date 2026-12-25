module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Profile
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Children

@[expose] public section

/-!
# A reached preliminary address for a synchronized block table

The demand contains the original pair and a bounded table in the
permutation cover. Its semantic condition is imposed only when the entries
actually describe the block constraints. The degree and the charge of this
address are independent of any prior answer.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w v : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w v) (S : System A.linear A.top.ker I)

def ExactCells (y : N.VectorPair) (a : I → I → N.Clipped) : Prop :=
  ∀ i j, answers (a i j).data = A.denote ⁻¹' S.table y.source y.target i j

theorem cells_solve (y : N.VectorPair) (a : I → I → N.Clipped) (h : A.ExactCells S y a) :
    Matches (A.onBlocks S) (fun i j => answers (a i j).data) = y.solutions := by
  change Matches _ _ = {g | N.action.act g y.source = y.target}
  rw [← A.solution,← S.table_matches]
  ext g
  exact forall_congr' fun i => Set.ext_iff.mp (h i ((A.onBlocks S).act i g)) g

end GI.Vector.Homogeneous.Relative

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}}

structure Attachment (R : Frame j) (t : Raised.Plan) (e : ℕ) where
  parent : Child R t e
  labels : Type
  [finite : Fintype labels]
  [dec : DecidableEq labels]
  many : 2 ≤ Fintype.card labels
  system : Split.System parent.problem.linear parent.problem.top.ker labels
  primitive : system.τ.Primitive
  reached : Mixed.Reached R e (parent.problem.attachment system)
  cells : labels → labels → parent.frame.Clipped

attribute [instance] Attachment.finite Attachment.dec

namespace Attachment

variable (a : Attachment R t e)

def gate := a.parent.problem.ExactCells a.system a.parent.pair a.cells

def Good (r : a.parent.frame.Raw) := a.gate → a.parent.pair.Good r

abbrev profile := a.parent.problem.attachment a.system

theorem mass_eq : a.profile.mass = a.parent.problem.profile.mass :=
  a.parent.problem.attachment_mass a.system a.many

end Attachment

def attachments (R : Frame j) (t : Raised.Plan) (e : ℕ) : Tariff.Auxiliary.{1} where
  Job := Attachment R t e
  Reply a := a.parent.frame.Raw
  Good a := a.Good
  label a := a.profile.label
  mass a := a.profile.mass
  positive a := by
    rw [a.mass_eq]
    exact (vectors R t e).positive a.parent

variable (inc : (attachments R t e).Inclusion X) (z : (Mixed.family R e X).Node)
    (a : Attachment R t e) (hs : Label.Step a.profile.label ((Mixed.family R e X).label z))

def attachPort : (Mixed.family R e X).Port z a.parent.frame.Raw a.Good a.profile.mass :=
  Mixed.included z inc a a.profile.mass le_rfl hs

theorem attachKind :
    ((Mixed.family R e X).label ((Mixed.family R e X).next z (attachPort inc z a hs).child)).kind =
      .preliminary := by
  change (X.label (inc.place a)).kind = _
  exact congrArg Label.kind (inc.label a)

end GI.Faithful.Ordinary.Frame.Quartic

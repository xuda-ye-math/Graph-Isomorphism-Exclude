module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Cell
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Chart

@[expose] public section

/-!
# Geometric data for a homogeneous leaf

The data contain a family of quotient maps and a formal action at
each label. All prices and correctness proofs of the actual cell
algorithm are derived separately. No transporter is a field of
either structure below.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open GI.Faithful.Ordinary.Elementary.Completion.Ticket Module
open GI.Position.Batches.Mixed

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {E V : Type} [Field E] [AddCommGroup V] [Module E V]

structure LabelModel (B : N.Packing N.initial a R) (A : C.Action i E V) where
  G : Type
  [group : Group G]
  [finite : Finite G]
  [dec : DecidableEq G]
  X : Type
  [points : Fintype X]
  [decX : DecidableEq X]
  colors : Type
  [decColors : DecidableEq colors]
  layout : Layout G X colors
  K : Subgroup (C.labels.stabilizer i)
  formal : A.Formal K layout (adaptiveWidth d N.dimension)
  assign : ∃ z : Selection B, Nonempty (layout.Assignment z.family.T)
  letters : 2 ^ Fintype.card layout.LetterRow ≤ N.dimension ^ 128
  index : K.index ≤ N.dimension^838

attribute [instance] LabelModel.group LabelModel.finite LabelModel.dec LabelModel.points
  LabelModel.decX LabelModel.decColors

structure Model (B : N.Packing N.initial a R) (budget : ℕ) where
  E : Type
  [field : Field E]
  [finite : Finite E]
  [dec : DecidableEq E]
  [prime : Algebra (ZMod p) E]
  [extension : Algebra N.powerBase.K E]
  degree : ℕ
  basis : Basis (Fin degree) (ZMod p) E
  degree_le : degree ≤ budget
  family : GI.Vector.Coordinates.Family (N.actionOver E)
  count : Fintype.card family.I ≤ N.dimension^132
  label : ∀ i, LabelModel B (family.actionOver count i)
  setup : ℕ
  setup_le : setup ≤ budget

attribute [instance] Model.field Model.finite Model.dec Model.prime Model.extension

abbrev SpanService :=
  ∀ {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Finite E] [DecidableEq E]
    [Algebra (ZMod p) E] {n : ℕ}, Basis (Fin n) (ZMod p) E → Auxiliary.Solver.{0,0} E

end GI.Vector.Affine.Frame.Coordinate

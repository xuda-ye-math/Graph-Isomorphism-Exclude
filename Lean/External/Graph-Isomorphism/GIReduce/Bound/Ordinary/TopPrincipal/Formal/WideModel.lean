module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Prepared

@[expose] public section

/-!
# Models charged to an arbitrary family of simple slots

A charge records the cardinal and weight estimates used by mixed
transport. This form allows the slots to come from a different chief
refinement from the one used to reach the homogeneous leaf.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open GI.Faithful.Ordinary.Elementary.Completion.Ticket Module
open GI.Position.Batches.Mixed

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]

structure Charge (Y : Layout G X ι) (dimension bound : ℕ) where
  I : Type
  [index : Fintype I]
  T : I → Type
  [groups : ∀ i, Group (T i)]
  [finite : ∀ i, Finite (T i)]
  assign : Y.Assignment T
  count : 2 ^ Fintype.card I ≤ dimension ^ 2
  weight : 2 ^ GI.Selection.omegaSum (fun i => GI.Vector.Source.width (T i)) ≤ bound

attribute [instance] Charge.index Charge.groups Charge.finite

structure WideLabel (A : C.Action i E V) (bound : ℕ) where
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
  charge : Charge layout N.dimension bound
  letters : 2 ^ Fintype.card layout.LetterRow ≤ N.dimension ^ 128
  index : K.index ≤ N.dimension ^ 838

attribute [instance] WideLabel.group WideLabel.finite WideLabel.dec WideLabel.points
  WideLabel.decX WideLabel.decColors

structure WideModel (N : Frame.{0,0} p P d) (bound budget : ℕ) where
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
  count : Fintype.card family.I ≤ N.dimension ^ 132
  label : ∀ i, WideLabel (family.actionOver count i) bound
  setup : ℕ
  setup_le : setup ≤ budget

attribute [instance] WideModel.field WideModel.finite WideModel.dec WideModel.prime WideModel.extension

end GI.Vector.Affine.Frame.Coordinate

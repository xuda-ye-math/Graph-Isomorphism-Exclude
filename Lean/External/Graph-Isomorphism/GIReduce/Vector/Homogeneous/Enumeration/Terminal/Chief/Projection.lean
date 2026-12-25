module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Match
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Native
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Realize

@[expose] public section

/-!
# Agreement of native mixed lifts with the displayed model

The section and the quotient basis are irrelevant to the resulting
projection identity. All induced actions are compared using the
original quotient map.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

namespace AtomRow

open Independent

variable {z : C.AtomRow} {w : z.table.AmbientAt} (h : z.Routing w)

set_option maxHeartbeats 1200000

attribute [local instance] rowAdd rowMod

namespace Routing

theorem projected :
    ∃ c : N.powerBase.Kˣ, ∀ v,
      z.columns.q (fourth N.powerBase.K (C.independentLift h.route) v) =
      (c : N.powerBase.K) • z.routeAct w (z.columns.q v) :=
  (h.route.extend C.otherSlots).quotient_native (C.refined N.powerBase.K)
    z.projectSlot z.mixedMotion w (C.independentLift h.route)
    (TensorProduct.lid N.powerBase.K N.V).symm
    (C.independentLift_extend h.route) h.aligned

theorem solution (T : End (ZMod p) N.V) (ht : C.independentEquations h.route T) (hn : T ≠ 0) :
    ∃ c : N.powerBase.Kˣ, ∀ v,
      z.columns.q (fourth N.powerBase.K (ht.equiv hn) v) =
      (c : N.powerBase.K) • z.cellAct w (z.columns.q v) := by
  rw [z.cellAct_route]
  exact quotient_scale (ht.equiv hn) (C.independentLift h.route) z.columns.q
    (z.routeAct w) (C.independent_proportional h.route T hn ht) h.projected

end Routing
end AtomRow
end GI.Vector.Affine.Frame.Chief

end

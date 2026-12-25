module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Order
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Projector
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Matrix

@[expose] public section

/-!
# The ordered product of the joint row projectors

The active tensor factors use their four retained labels in order.
The spectral product follows the list of other slots.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (main : GI.CFSG.Factors)

variable (r : Fin (C.jointRows main).length)

def rowActive (a : C.activeSlots) : End N.powerBase.K N.Fourth :=
  let A := fun k : Fin 4 => C.activeProject main a ((C.atRow main r).simpleLabel a k)
  TensorProduct.map (TensorProduct.map (A 0) (A 1)) (TensorProduct.map (A 2) (A 3))

def rowProject : End N.powerBase.K N.Fourth :=
  (C.activeRows.map (C.rowActive main r)).prod *
    (C.lineSlots.map fun j => C.localBlock j ((C.jointRows main).get r (.inr j))).prod

end GI.Vector.Affine.Frame.Chief

end

module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Quotients
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Dimension

@[expose] public section

/-!
# The mixed model on an active chief row

Its source charge names the original simple factors before any
partition by row. Therefore a single bound for this chief series
can pay for every reached mixed model, including its letter positions.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

abbrev sourceWeight (C : N.Chief) :=
  2 ^ GI.Selection.omegaSum (fun i : C.activeSlots => GI.Vector.Source.width (C.movingType i))

namespace AtomRow

variable (z : C.AtomRow)

def wide : Coordinate.WideLabel z.action C.sourceWeight :=
  z.scheme.wideLabel (C.joint_count z.main) z.row
    (X := C.activeSlots) (U := C.otherSlots) (π := z.perm)
    z.split (Equiv.refl (C.activeSlots ⊕ C.otherSlots))
    (fun _ _ => rfl) C.movingType (fun g i => ⟨C.movingAt g.val i _ rfl⟩)
    C.active_count le_rfl (Ω := z.lettersAt) z.labels z.J z.q z.hJ
    z.smallGroup z.smallAction z.bigAction
    (fun _ => LinearEquiv.refl N.powerBase.K N.powerBase.K)
    z.fixedSmall z.fixedLarge z.smallList z.smallList_full
    z.positions z.positions_full z.positions_nodup
    (h := z.costDim) z.large_test z.retained z.costDim_prod

end AtomRow
end GI.Vector.Affine.Frame.Chief

end

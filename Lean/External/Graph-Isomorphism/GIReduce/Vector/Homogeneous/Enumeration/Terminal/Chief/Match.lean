module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.WideAction
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.JointMoves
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

set_option maxHeartbeats 330000

attribute [local instance] rowAdd rowMod

section
variable (z w)

def routeAct : z.family.W z.label ≃ₗ[N.powerBase.K] z.family.W z.label :=
  z.mixedMotion.operator w

def cellAct : z.family.W z.label ≃ₗ[N.powerBase.K] z.family.W z.label :=
  mixedWreathAct z.display w

theorem cellAct_route : z.cellAct w = z.routeAct w :=
  z.scheme.wide_action (bound := C.sourceWeight) (C.joint_count z.main) z.row
    (X := C.activeSlots) (U := C.otherSlots) (π := z.perm)
    z.split (Equiv.refl (C.activeSlots ⊕ C.otherSlots))
    (fun _ _ => rfl) C.movingType (fun g i => ⟨C.movingAt g.val i _ rfl⟩)
    C.active_count le_rfl (Ω := z.lettersAt) z.labels z.J z.q z.hJ
    z.smallGroup z.smallAction z.bigAction
    (fun _ => LinearEquiv.refl N.powerBase.K N.powerBase.K)
    z.fixedSmall z.fixedLarge z.smallList z.smallList_full
    z.positions z.positions_full z.positions_nodup
    (h := z.costDim) z.large_test z.retained z.costDim_prod
    z.columns.quotientBasis w

end

end AtomRow
end GI.Vector.Affine.Frame.Chief

end

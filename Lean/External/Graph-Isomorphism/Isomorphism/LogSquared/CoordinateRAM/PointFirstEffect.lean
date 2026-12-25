module

public import Isomorphism.LogSquared.CoordinateRAM.PointFirstIndex

@[expose] public section

/-! # Compare identity anchors using any row in the same regular orbit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
variable (a : PointBoard)

theorem first_position (k : a.Place) :
    (a.ordered (a.firstIndex k)).val.1 = Ordered.slot a.places k := by
  rw [a.front,positionOf,a.first_spec]
  rfl

theorem back_image (g : a.D.lifted.ambient) (j : Fin a.points.length) :
    a.ordered ((a.fullAction g)⁻¹ j) =
      a.D.lifted.mixedAction.act (a.ordered j) g :=
  (a.full_inverse g j).symm

theorem compare_first (k : a.Place) (g h : a.D.lifted.ambient) :
    ((a.fullAction g)⁻¹ (a.firstIndex k)).val = ((a.fullAction h)⁻¹ (a.firstIndex k)).val ↔
    a.D.lifted.mixedAction.act (a.D.lifted.identityPoint (Ordered.slot a.places k)) g =
      a.D.lifted.mixedAction.act (a.D.lifted.identityPoint (Ordered.slot a.places k)) h := by
  rw [Fin.val_inj,← a.ordered.injective.eq_iff,a.back_image,a.back_image]
  let u := a.ordered (a.firstIndex k)
  rw [← a.first_position]
  change a.D.lifted.mixedAction.act u g = a.D.lifted.mixedAction.act u h ↔ _
  rw [← a.D.lifted.embed_injective.eq_iff,← a.D.lifted.embed_injective.eq_iff
    (a := a.D.lifted.mixedAction.act (a.D.lifted.identityPoint u.val.1) g),
    Layout.identityPoint_apply,Layout.identityPoint_apply]
  change (g.val.outer⁻¹ u.val.1,u.val.2 * g.val.base u.val.1) =
    (h.val.outer⁻¹ u.val.1,u.val.2 * h.val.base u.val.1) ↔ _
  simp only [Prod.mk.injEq,mul_right_inj,u]

abbrev visibleOuter := Ordered.outer a.D.lifted.action a.places

theorem back_position (k : a.Place) (g : a.D.lifted.ambient) :
    (a.positionOf ((a.fullAction g)⁻¹ (a.firstIndex k))).val = ((a.visibleOuter g)⁻¹ k).val := by
  have e : a.positions.get (a.positionOf ((a.fullAction g)⁻¹ (a.firstIndex k))) =
      Ordered.slot a.places ((a.visibleOuter g)⁻¹ k) := by
    rw [← a.front, a.back_image,visibleOuter,Ordered.inverse_apply,← a.first_position]
    rfl
  exact congrArg Fin.val (a.D.positionOrder.distinct.get_inj_iff.mp
    (show _ = a.positions.get (a.siteAt ((a.visibleOuter g)⁻¹ k)) from e))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

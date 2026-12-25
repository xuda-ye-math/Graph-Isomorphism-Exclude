module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightInstalled

@[expose] public section

/-! # Retain actual lifts in the order used by the light solver -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable {b : α → CutRow}


section
variable (v : CutRow)
attribute [local instance] upper_finite

abbrev lifts : List v.H :=
  internalGenerators _ _ (cutList_spec v.a.D v.a.embedFixed v.k v.s v.generated).1

abbrev imageMap := (GI.LogSquared.Positions.Mixed.Chart.projected v.a.D v.a.embedFixed v.k).rangeRestrict

theorem lifted_order : v.lifts.map (v.u.comp v.H.subtype) = v.kernel.map v.u := by
  unfold lifts internalGenerators
  rw [List.map_pmap]
  exact List.pmap_eq_map (f := ⇑v.u) _

theorem image_order : v.lifts.map v.imageMap =
    projectedList v.a.D v.a.embedFixed v.k v.s v.generated := rfl

end

theorem ScanCut.lifted (h : ScanCut Γ b) :
    PermList Γ (fun i => (b i).lifts.map ((b i).u.comp (b i).H.subtype)) :=
  h.lists.2.congr fun i => congrArg (Codec.permutation _).list.put (b i).lifted_order.symm

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

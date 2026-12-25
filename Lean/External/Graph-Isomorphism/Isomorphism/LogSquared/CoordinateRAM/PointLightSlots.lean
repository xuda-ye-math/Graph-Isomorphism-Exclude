module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightReserve

@[expose] public section

/-! # Retain light positions in the order of the compressed presentation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

def embed : Fin c.node.degree ↪ c.a.Place where
  toFun j := Ordered.number c.a.places (c.root.board.slot j).val
  inj' _ _ h := c.root.board.slot.injective
    (Subtype.ext ((Ordered.number c.a.places).injective h))

theorem slot (j : Fin c.node.degree) :
    Ordered.slot c.a.places (c.embed j) = (c.root.board.slot j).val :=
  (Ordered.number c.a.places).symm_apply_apply _

theorem offsets_eq :
    offsets c.embed =
      (c.a.places.inside (c.a.D.lifted.kept c.cut.field)).map fun j => (c.a.numberAt j).val := by
  have he : c.node.R.positions.map Subtype.val =
      c.a.places.inside (c.a.D.lifted.kept c.cut.field) := by
    change ((c.a.D.presentation c.d.layout c.a.s).listed _).map _ = _
    rw [Presentation.listed,List.map_pmap]
    simp
    rfl
  erw [← he,List.map_map]
  change _ = c.node.R.positionsDomain.points.map _
  erw [← Ordered.listing,List.map_map]
  rfl

theorem slots (h : CutRow.Display Γ (fun i => (q i).cut))
    (u : CutRow.Colors Γ (fun i => (q i).a)) : Slots Γ (fun i => (q i).embed) := by
  apply Slots.ofWord h.names.toLengths.places
  exact (Cover.Shown.inside (h.maskKept u)).congr fun i =>
    congrArg Codec.nat.list.put (q i).offsets_eq.symm

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

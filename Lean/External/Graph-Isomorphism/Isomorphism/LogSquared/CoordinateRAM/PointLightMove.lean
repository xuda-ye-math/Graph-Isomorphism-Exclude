module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightIndex
public import Isomorphism.LogSquared.CoordinateRAM.PointMeetings

@[expose] public section

/-! # Recover the action on the light list from the original faithful permutation -/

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
open GI.Position.Equalizer GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.First.Quartic.LabelScheme
variable (a : PointBoard)

open GI.Position.Batches
attribute [local instance] pointType ambientEq

abbrev lightAction := RightAction.ofPerm
  (positionImage (light a.D (namedMap a.D a.upper.subtype)) (MonoidHom.id a.fixedGroup))

theorem light_move (k : a.LightSite) (g : a.fixedGroup) :
    ((a.visibleOuter g.val.val)⁻¹ (a.numberAt k.val)).val =
      (a.numberAt (a.lightAction.act k g).val).val := by
  apply congrArg Fin.val
  apply (Ordered.slot a.places).injective
  rw [visibleOuter,Ordered.inverse_apply]
  change g.val.val.val.outer⁻¹ ((Ordered.number a.places).symm (Ordered.number a.places k.val)) =
    (Ordered.number a.places).symm (Ordered.number a.places _)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem Names.moveLight (h : Names Γ x) (k : ∀ i, (x i).LightSite)
    (hk : Num Γ (fun i => ((x i).lightAt (k i)).val))
    (g : ∀ i, (x i).fixedGroup) (hg : Scan.Table Γ (fun i => (x i).stabilizerAction (g i))) :
    Num Γ (fun i => ((x i).lightAt ((x i).lightAction.act (k i) (g i))).val) := by
  have u := h.toLengths.outerTable (fun i => (g i).val.val) hg
  apply h.refilter
  exact ((u.inv h.toLengths.places).apply (j := fun i => (x i).numberAt (k i).val)
    (h.unfilter k hk)).congr fun i => (x i).light_move (k i) (g i)

theorem Names.lightPower (h : Names Γ x)
    (B : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i) :
    Num Γ (fun i => 2 ^ Fintype.card (x i).LightSite) := by
  obtain ⟨m,hm,he⟩ := B
  apply (Cap.capped hm h.lightCount).congr
  intro i
  exact min_eq_right ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Fintype.card_subtype_le _)).trans (he i))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

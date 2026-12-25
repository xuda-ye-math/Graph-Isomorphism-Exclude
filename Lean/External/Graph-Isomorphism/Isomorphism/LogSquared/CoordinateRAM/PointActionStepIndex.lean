module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionView

@[expose] public section

/-! # Read the forward base in the table at the queried position -/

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

open GI.Position.Equalizer
open GI.Tables
open RosterRead


theorem sameRows (a : PointBoard) (g : a.A.ambient) (z : a.X) :
    (a.locals (g.val.outer z)).map Subtype.val = (a.locals z).map Subtype.val := by
  let rows := fun i => ((a.D.chart i).elements.rows.map (a.D.chart i).project).map Subtype.val
  exact congrArg rows (a.A.color_eq g z)

theorem AmbientData.stepIndex {g : ∀ i, (x i).A.ambient} (h : AmbientData Γ x g)
    (z : ∀ i, (x i).X) (hz : Known Γ x z) :
    ∃ j : ∀ i, Fin ((x i).locals (z i)).length, Num Γ (fun i => (j i).val) ∧
      ∀ i, (g i).val.base ((g i).val.outer (z i)) = (((x i).locals (z i)).get (j i)).val := by
  obtain ⟨k,hk,q⟩ := h.entry _ (h.forward z hz)
  have len (i : α) := congrArg List.length (sameRows (x i) (g i) (z i))
  simp only [List.length_map] at len
  refine ⟨fun i => (k i).cast (len i),hk,fun i => (q i).trans ?_⟩
  have t := congrArg (fun l => l[(k i).val]?) (sameRows (x i) (g i) (z i))
  have b := ((k i).cast (len i)).isLt
  change (k i).val < ((x i).locals (z i)).length at b
  simp only [List.getElem?_map,List.getElem?_eq_getElem (k i).isLt,
    List.getElem?_eq_getElem b,Option.map_some,Option.some.injEq] at t
  exact t

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

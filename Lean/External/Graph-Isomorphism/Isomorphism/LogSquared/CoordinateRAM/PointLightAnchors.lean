module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightMasks

@[expose] public section

/-! # Read identity anchors from their unit cells in the chart order -/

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


open GI.Position.Equalizer GI.Position.WreathAction

abbrev mark (a : PointBoard) (k : a.X) := (a.ordered.symm (a.D.lifted.identityPoint k)).val

theorem mark_eq (a : PointBoard) (j : a.Site) :
    mark a (a.positions.get j) = (a.cellIndex (a.unitCell j)).val := by
  apply congrArg Fin.val
  apply a.ordered.injective
  rw [Equiv.apply_symm_apply]
  change _ = a.fullPoint (a.atIndex _)
  rw [a.cell_spec]
  apply a.D.lifted.embed_injective
  exact Prod.ext rfl (a.unit_entry j).symm

theorem marks (h : CoverTests Γ x) :
    Word Γ (fun i => Codec.nat.list.put ((x i).positions.map (mark (x i)))) := by
  let n := fun i => (x i).positions.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have v := h.pull inc
  have w := v.toLengths.indexCell _ (v.unit Sigma.snd (Num.finIndex Γ n))
  have t : Num (Γ.bindFin n) (fun z => mark (x z.1) ((x z.1).positions.get z.2)) :=
    w.congr fun z => (mark_eq (x z.1) z.2).symm
  apply (Word.vector h.count (f := fun i j => mark (x i) ((x i).positions.get j)) t).congr
  intro i
  exact congrArg Codec.nat.list.put (List.ofFn_getElem_eq_map (x i).positions (mark (x i)))

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

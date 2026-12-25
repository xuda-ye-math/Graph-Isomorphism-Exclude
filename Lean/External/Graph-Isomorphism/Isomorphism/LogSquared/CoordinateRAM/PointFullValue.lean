module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullTable

@[expose] public section

/-! # Read a projected row without changing its address in the covering table -/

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

variable (a : PointBoard)

abbrev shade (j : a.Site) := a.A.color (a.axis j)
abbrev liftRow (c : a.Cell) := (a.coverAt (a.axis c.1)).get (c.2.cast (a.coverLength c.1))
abbrev entry (c : a.Cell) : a.D.Base := (a.liftRow c).val

theorem read_rows (z : a.X) :
    (a.locals z).map Subtype.val =
      (a.coverAt z).map (fun g => a.D.read (a.A.color z) g.val) := by
  simp only [locals,ChartNumber.localRows,coverAt,Atlas.atColor,List.map_map,Function.comp_def,
    Atlas.read_encode]

theorem read_entry (c : a.Cell) : a.D.read (a.shade c.1) (a.entry c) = a.value c :=
  (RowPoints.rankedPair _ _ _ _ (a.read_rows (a.axis c.1)) c.2 (a.coverLength c.1)).symm

theorem eq_entry {c d : a.Cell} (e : c.1 = d.1) :
    a.entry c = a.entry d ↔ c.2.val = d.2.val := by
  rcases c with ⟨i,k⟩
  rcases d with ⟨j,l⟩
  change i = j at e
  subst j
  have hn : (a.coverAt (a.axis i)).Nodup :=
    (a.D.chart (a.shade i)).elements.unique.map (a.D.encode _).injective
  dsimp only [entry,liftRow]
  rw [Subtype.val_inj,hn.get_inj_iff,Fin.ext_iff]
  rfl

theorem entry_full (j : a.Site) :
    ∃ k : Fin (a.span j), a.entry ⟨j,k⟩ = 1 := by
  obtain ⟨k,e⟩ := List.mem_iff_get.mp (a.D.color_full (a.shade j) 1)
  refine ⟨k.cast (a.coverLength j).symm,?_⟩
  exact congrArg Subtype.val e

theorem lifted_test (g : a.D.lifted.ambient) (c d : a.Cell) :
    a.raisedTurn g c = a.fullPoint d ↔
      g.val.outer⁻¹ (a.axis c.1) = a.axis d.1 ∧
      a.entry c * g.val.base (a.axis c.1) = a.entry d :=
  a.D.lifted.embed_injective.eq_iff.symm.trans Prod.ext_iff

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

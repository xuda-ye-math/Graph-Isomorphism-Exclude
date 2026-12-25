module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixAccess
public import Isomorphism.LogSquared.CoordinateRAM.PointLaw

@[expose] public section

/-! # Local products with the same row numbers as the recovered matrices -/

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
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

variable (a : PointBoard) (k : Heavy a.A a.w a.u)

theorem site_count : a.span (a.siteOf k.val) = (a.localChart k).elements.rows.length := by
  refine (a.coverLength _).trans ?_
  change (a.coverAt (a.axis (a.siteOf k.val))).length = _
  rw [axis_siteOf]
  exact List.length_map _

def siteCell (g : (a.localChart k).G) : a.Cell :=
  ⟨a.siteOf k.val,(Roster.position (a.localChart k).elements g).cast (a.site_count k).symm⟩

theorem site_product (g h f : (a.localChart k).G) :
    a.entry (a.siteCell k g) * a.entry (a.siteCell k h) = a.entry (a.siteCell k f) ↔ g*h = f := by
  rw [a.by_numbers (a.siteCell k g) (a.siteCell k h) (a.siteCell k f) rfl rfl]
  let L := (a.localChart k).elements
  change law (a.D.chart (a.A.color (a.axis (a.siteOf k.val)))).elements.rows
    (Roster.rank L g) (Roster.rank L h) (Roster.rank L f) ↔ _
  rw [axis_siteOf]
  have e (x : (a.localChart k).G) : L.rows[Roster.rank L x]?.getD 1 = x := by
    rw [List.getElem?_eq_getElem (show Roster.rank L x < L.rows.length from (Roster.position L x).isLt),Option.getD_some]
    exact Roster.retrieve L x
  change law L.rows _ _ _ ↔ _
  rw [law,e,e,e]

variable (s : CoverTests Γ x) (j : ∀ i, Heavy (x i).A (x i).w (x i).u)
    (hj : Num Γ (fun i => ((x i).numberAt (j i).val).val))

include s hj in
theorem CoverTests.chartOrder :
    Num Γ (fun i => ((x i).localChart (j i)).elements.rows.length) :=
  (s.spans (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ (fun i => (x i).siteOf (j i).val)
    hj).congr fun i => (x i).site_count (j i)

include s hj in
theorem CoverTests.chartProduct (g h f : ∀ i, ((x i).localChart (j i)).G)
    (hg : Num Γ (fun i => Roster.rank ((x i).localChart (j i)).elements (g i)))
    (hh : Num Γ (fun i => Roster.rank ((x i).localChart (j i)).elements (h i)))
    (hf : Num Γ (fun i => Roster.rank ((x i).localChart (j i)).elements (f i))) :
    Num Γ (fun i => bit (g i * h i = f i)) :=
  (s.mul (fun i => (x i).siteCell (j i) (g i)) (fun i => (x i).siteCell (j i) (h i))
    (fun i => (x i).siteCell (j i) (f i)) ⟨hj,hg⟩ ⟨hj,hh⟩ ⟨hj,hf⟩
    (fun _ => rfl) (fun _ => rfl)).congr fun i =>
      congrArg bit (propext ((x i).site_product _ _ _ _))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightAnchors
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Child

@[expose] public section

/-! # The presentation uses the same ordered points and the same unit anchors -/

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
open GI.LogSquared.Positions.Mixed

section
variable (a : PointBoard) [Fintype a.I] {r : ℕ} (h : LinearLayout a.A a.w a.u r a.p)

abbrev data := a.D.presentation h a.s

omit [Fintype a.I] in
theorem distinct_at (k : a.X) : (a.coverAt k).Nodup :=
  (a.D.chart (a.A.color k)).elements.unique.map (a.D.encode _).injective

theorem domain_eq : (data a h).domain.points = a.coverDomain := by
  have same : (a.D.roster h).localList = a.coverAt :=
    funext fun k => (distinct_at a k).dedup
  change a.D.lifted.points a.positions (a.D.roster h).localList = _
  rw [same]

theorem domain_ordered : (data a h).domain.points.map a.ordered.symm =
    List.finRange a.points.length := by
  rw [domain_eq]
  refine List.ext_get (by rw [List.length_map,List.length_finRange]; exact a.full_length.symm) ?_
  intro i hi hi'
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_finRange]
  apply a.ordered.symm_apply_eq.mpr
  exact (a.full_get ⟨i,by simpa using hi'⟩).symm

end
end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

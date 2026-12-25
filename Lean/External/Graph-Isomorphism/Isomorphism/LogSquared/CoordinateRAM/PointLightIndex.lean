module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightOrder

@[expose] public section

/-! # Convert ordered light ranks to full ranks and back by a unique search -/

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

abbrev filtered (k : a.LightSite) := Ordered.index a.lightPlaces k

theorem locateLight (k : a.LightSite) : a.lights.get (a.filtered k) = k :=
  (Ordered.index a.lightPlaces).symm_apply_apply k

theorem light_iff (k : a.LightSite) (j : Fin a.lights.length) :
    (a.numberAt (a.lights.get j).val).val = (a.numberAt k.val).val ↔ j.val = (a.lightAt k).val := by
  rw [Fin.val_inj,numberAt,numberAt,Equiv.apply_eq_iff_eq,← Subtype.ext_iff]
  change _ ↔ j.val = (a.filtered k).val
  refine (iff_of_eq (congrArg (fun z => a.lights.get j = z) (a.locateLight k).symm)).trans ?_
  exact a.lightPlaces.distinct.get_inj_iff.trans ⟨congrArg Fin.val,Fin.ext⟩

theorem Names.unfilter (h : Names Γ x) (k : ∀ i, (x i).LightSite)
    (hk : Num Γ (fun i => ((x i).lightAt (k i)).val)) :
    Num Γ (fun i => ((x i).numberAt (k i).val).val) := by
  have t : Num Γ (fun i => ((x i).numberAt ((x i).lights.get ((x i).filtered (k i))).val).val) :=
    h.lightList.get (fun i => (x i).filtered (k i)) hk
  exact t.congr fun i => by rw [(x i).locateLight]

theorem Names.refilter (h : Names Γ x) (k : ∀ i, (x i).LightSite)
    (hk : Num Γ (fun i => ((x i).numberAt (k i).val).val)) :
    Num Γ (fun i => ((x i).lightAt (k i)).val) := by
  let n := fun i => (x i).lights.length
  have t : Num (Γ.bindFin n) (fun z => ((x z.1).numberAt
    ((x z.1).lights.get z.2).val).val) := h.lightList.entries
  apply Solvable.uniqueValue h.lightList.count (fun i => ((x i).filtered (k i)).isLt)
  exact (bit_eq_num t (hk.liftFin n)).congr fun z =>
    congrArg bit (propext ((x z.1).light_iff (k z.1) z.2))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

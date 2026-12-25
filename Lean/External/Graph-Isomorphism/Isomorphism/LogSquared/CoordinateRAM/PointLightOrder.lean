module

public import Isomorphism.LogSquared.CoordinateRAM.PointFirstRead
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter

@[expose] public section

/-! # Filter the position list to obtain light ranks in the original order -/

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

abbrev LightSite := Light a.A a.w a.u
abbrev lights := lightOrder a.D
def lightPlaces : Tables.Subset.Domain a.LightSite :=
  ⟨a.lights,suborder_distinct a.D _,suborder_full a.D _⟩

abbrev numberAt (i : a.X) := Ordered.number a.places i
abbrev lightAt (i : a.LightSite) := Ordered.number a.lightPlaces i

theorem place_get (j : a.Site) : (a.numberAt (a.positions.get j)).val = j.val := by
  rw [numberAt,Ordered.rank]
  exact List.get_idxOf a.D.positionOrder.distinct j

theorem Names.positionsVisible (h : Names Γ x) :
    Archive.Visible Γ (fun i k => ones ((x i).numberAt k).val) (fun i => (x i).positions) := by
  apply Archive.visible h.count
  exact Num.congr (Num.finIndex Γ _) fun z => ((x z.1).place_get z.2).symm

theorem Names.lightList (h : Names Γ x) :
    Archive.Visible Γ (fun i k => ones ((x i).numberAt k.val).val) (fun i => (x i).lights) := by
  let p := fun i k => decide ((x i).w ((x i).A.color k) < Nat.clog 2 ((x i).u+2))
  let n := fun i => (x i).positions.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have test := bit_not (h.heavy inc Sigma.snd (Num.finIndex Γ n))
  have hf := h.positionsVisible.filter p (test.congr fun z =>
    congrArg bit (propext (by simp only [p,isHeavy,decide_eq_true_eq,not_le])))
  unfold Archive.Visible at hf ⊢
  refine Eq.mp (congrArg (Archive.Records Γ id) (funext fun i => ?_)) hf
  exact (List.attachWith_map_val (f := fun k => ones ((x i).numberAt k).val) _).symm

theorem Names.lightCount (h : Names Γ x) : Num Γ (fun i => Fintype.card (x i).LightSite) :=
  h.lightList.count.congr fun i => Ordered.length (x i).lightPlaces

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

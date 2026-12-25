module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreConvert

@[expose] public section

/-! # Price only the positions and the local width in the selection surface -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates
open GI.Position.Equalizer GI.RAM.ShortRead GI.RAM.QuarticProjection
attribute [local instance] pointType

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    {S : α → Type} [∀ i, Group (S i)] [∀ i, DecidableEq (S i)]
    (η : ∀ i, S i →* (x i).D.lifted.ambient) (hi : ∀ i, Function.Injective (η i))

theorem pointRanks (a : PointBoard) :
    a.coverDomain.map a.ordered.symm = List.finRange a.points.length := by
  refine List.ext_get (by rw [List.length_map,List.length_finRange]; exact a.full_length.symm) ?_
  intro i hi hi'
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_finRange]
  apply a.ordered.symm_apply_eq.mpr
  exact (a.full_get ⟨i,by simpa using hi'⟩).symm

variable (d : Lengths Γ x)
    (B : ∃ n, Num Γ n ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ n i)
    (W : ∃ m, Num Γ m ∧ ∀ i, 2 ^ (r i ^ 2) ≤ m i)
    (r0 : Num Γ r)
    (U : Word Γ (fun i => Codec.nat.list.put ((x i).positions.map
      (fun k => ((x i).ordered.symm ((x i).D.lifted.identityPoint k)).val))))
include d B W r0 U

theorem surface : SelectionRAM.Surface Γ (fun i => scene (x i) (h i) (η i) (hi i)) := by
  obtain ⟨m,hm,le⟩ := W
  have hr : Num Γ (fun i => r i ^ 2) := (r0.mul r0).congr fun _ => (pow_two _).symm
  have ht := GI.RAM.First.Quartic.Terminal.twoPow hr hm le
  refine ⟨d.places,d.total,SelectionRAM.cap_num (t := fun i => r i ^ 2) d.places ht B,U,?_⟩
  exact SelectionRAM.numbered_points (fun i => (x i).ordered.symm)
    (fun i => (x i).coverDomain) d.total (fun i => pointRanks (x i))

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

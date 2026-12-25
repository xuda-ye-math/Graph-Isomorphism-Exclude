module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixSound

@[expose] public section

/-! # Expose the heavy positions in the original atlas order -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.RAM.First.Quartic.LabelScheme
open PrefixRead BranchPlan.Reached
theorem Names.heavyList (h : Names Γ x) :
    Archive.Visible Γ (fun i k => ones ((x i).numberAt k.val).val) (fun i => heavyOrder (x i).D) := by
  let p := fun i k => decide (Nat.clog 2 ((x i).u+2) ≤ (x i).w ((x i).A.color k))
  let n := fun i => (x i).positions.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have test := h.heavy inc Sigma.snd (Num.finIndex Γ n)
  have hf := h.positionsVisible.filter p (test.congr fun z =>
    congrArg bit (propext (by simp only [p,isHeavy,decide_eq_true_eq])))
  unfold Archive.Visible at hf ⊢
  refine Eq.mp (congrArg (Archive.Records Γ id) (funext fun i => ?_)) hf
  exact (List.attachWith_map_val (f := fun k => ones ((x i).numberAt k).val) _).symm


theorem Names.heavyRanks [∀ i, Fintype (x i).I] (h : Names Γ x) :
    Archive.Visible Γ (fun i k => Codec.nat.put (Roster.rank (Hit.sites (x i)) k))
      (fun i => heavyOrder (x i).D) := by
  apply Archive.visible h.heavyList.count
  apply (Num.finIndex Γ _).put.congr
  intro z
  exact congrArg Codec.nat.put (Roster.rank_at (Hit.sites (x z.1)) z.2).symm

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

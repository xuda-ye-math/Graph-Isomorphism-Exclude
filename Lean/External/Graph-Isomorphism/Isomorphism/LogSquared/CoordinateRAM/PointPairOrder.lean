module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairScan
public import GITheory.LogSquared.Models.NaturalCover

@[expose] public section

/-! # The evaluation pairing is unchanged by simultaneous reindexing -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Classical.Twist.Data
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    {k : ℕ} (s : CoverTable F) (e : Fin k ≃ I)

omit [Field F] in
theorem vector_rows : (vectorOrder s e).rows =
    (tuples s.rows k).map (fun v => v ∘ e.symm) := by
  have h : List.Sublist (vectorOrder s e).rows ( (tuples s.rows k).map (fun v => v ∘ e.symm)) :=
    List.dedup_sublist _
  apply h.eq_of_length
  rw [(vectorOrder s e).length,List.length_map,tuples_size,s.length,Nat.card_fun,
    ← Nat.card_congr e,Nat.card_fin]

omit [Fintype F] [DecidableEq F] [DecidableEq I] in
theorem zero_map (v : List (Fin k → F)) :
    zeroAt (v.map fun a => a ∘ e.symm) = zeroAt v := by
  funext b c
  apply propext
  have re (x y : Fin k → F) :
      dotProduct (x ∘ e.symm) (y ∘ e.symm) = dotProduct x y :=
    Equiv.sum_comp e.symm (fun i => x i * y i)
  constructor
  · rintro ⟨i,hi,j,hj,p⟩
    refine ⟨i.cast (List.length_map _),hi,j.cast (List.length_map _),hj,?_⟩
    simpa only [List.get_eq_getElem,List.getElem_map,re,Fin.val_cast] using p
  rintro ⟨i,hi,j,hj,p⟩
  refine ⟨i.cast (List.length_map _).symm,hi,j.cast (List.length_map _).symm,hj,?_⟩
  simpa only [List.get_eq_getElem,List.getElem_map,re,Fin.val_cast] using p

theorem zero_order : zeroAt (vectorOrder s e).rows = zeroAt (tuples s.rows k) := by
  rw [vector_rows,zero_map]

end GI.LogSquared.Wide.Wire.ModelPlay
end

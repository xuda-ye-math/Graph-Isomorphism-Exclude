module

public import GIReduce.LogSquared.Coordinates.PlaneTable

@[expose] public section

/-! # The initial natural vector list is a complete table without repetition -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data

namespace PlaneScan
variable {F : Type} [Fintype F]

def start (t : CoverTable F) (n : ℕ) : CoverTable (Fin n → F) where
  rows := Readout.rows t (Equiv.refl _)
  all := Readout.full _ _
  unique := by
    classical
    let xs := Readout.rows t (Equiv.refl (Fin n))
    have he : xs.toFinset = Finset.univ := Finset.eq_univ_of_forall fun x =>
      List.mem_toFinset.mpr (Readout.full t _ x)
    apply List.nodup_iff_length_dedup_eq.mpr
    change xs.dedup.length = xs.length
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup,
      he,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    rw [show xs = Readout.rows t _ from rfl,Readout.rows,List.length_map,tuples_size,
      t.length,Nat.card_eq_fintype_card]

end PlaneScan
end GI.LogSquared.Coordinates.Native
end

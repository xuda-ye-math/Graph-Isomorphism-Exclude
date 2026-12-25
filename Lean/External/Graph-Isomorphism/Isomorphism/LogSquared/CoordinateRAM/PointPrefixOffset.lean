module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRank

@[expose] public section

/-! # Locate an element in a concatenation of rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

open GI.LogSquared.Models
namespace Roster
variable {X Y : α → Type} {v : ∀ i, CoverTable (X i)} {f : ∀ i, CoverTable (Y i)}
    {x : ∀ i, List (X i) × List (Y i)}

variable {I T : Type}
def offset (l : List I) (size : I → ℕ) (k : ℕ) :=
  ∑ j : Fin l.length, if j.val < k then size (l.get j) else 0

theorem flat_entry (t : I → List T) (l : List I) (k : Fin l.length)
    (s : Fin (t (l.get k)).length) :
    ∃ h, (l.flatMap t)[offset l (fun i => (t i).length) k.val + s.val]'h =
      (t (l.get k)).get s := by
  induction l with
  | nil => exact Fin.elim0 k
  | cons i l ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [offset,Fin.val_zero,Nat.not_lt_zero,ite_false,Finset.sum_const_zero,
        zero_add,List.flatMap_cons,List.get_cons_zero] at *
      exact ⟨by simp only [List.length_append]; omega, List.getElem_append_left s.isLt⟩
    | succ k =>
      obtain ⟨h,eq⟩ := ih k s
      have e : offset (i::l) (fun u => (t u).length) k.succ.val =
          (t i).length + offset l (fun u => (t u).length) k.val := by
        simp only [offset,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
          Nat.zero_lt_succ,ite_true,List.get_cons_zero,Nat.succ_lt_succ_iff]
        rfl
      rw [e,add_assoc,List.flatMap_cons]
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact eq

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

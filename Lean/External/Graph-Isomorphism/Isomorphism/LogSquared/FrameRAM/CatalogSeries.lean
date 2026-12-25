module

public import Isomorphism.LogSquared.FrameRAM.CatalogBuild

@[expose] public section

/-! # Process a sequence of local subgroups without retaining prior lists -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Subgroup
namespace LocalSylow
variable {G : Type} [Group G]


namespace Catalog
variable {m : ℕ} (c : Fin m → Catalog G) (s : List G) (n : ℕ)

def track : ℕ → List G
  | 0 => s
  | j+1 => if h : j < m then (c ⟨j,h⟩).repeatPass (track j) n (n*n) else track j

theorem advance (j : Fin m) :
    track c s n (j.val+1) = (c j).repeatPass (track c s n j.val) n (n*n) := by
  rw [track,dite_eq_left j.isLt]

theorem bound (u : G →* Perm n) (hf : Function.Injective u) (k : ℕ) :
    (track c s n k).length ≤ s.length+n*n := by
  induction k with
  | zero => exact Nat.le_add_right _ _
  | succ k ih =>
    rw [track]
    split
    · exact Catalog.space _ _ u hf ih (Nat.le_add_left _ _) _
    exact ih

variable [Finite G]

theorem joint (K : Subgroup G) (hk : ∀ j, (c j).K ≤ K) (k : ℕ) :
    listGroup (track c s n k) ⊔ K = listGroup s ⊔ K := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [track]
    split
    · rename_i h
      have e := congrArg (· ⊔ K) ((c ⟨k,h⟩).keeps (track c s n k) n (n*n))
      rw [sup_assoc,sup_eq_right.mpr (hk _),sup_assoc,sup_eq_right.mpr (hk _)] at e
      exact e.trans ih
    exact ih

theorem crossed (u : G →* Perm n) (hf : Function.Injective u) (j : Fin m) (k : ℕ)
    (hj : j.val < k) :
    Group.IsSolvable ((c j).K ⊓ listGroup (track c s n k) : Subgroup G) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · have _ := ih h
      rw [track]
      by_cases hl : k < m
      · rw [dite_eq_left hl]
        exact Group.isSolvable_of_isSolvable_injective
          (inclusion_injective (inf_le_inf_left (c j).K (Catalog.below _ _ _ _)))
      rwa [dite_eq_right hl]
    rw [advance]
    exact (c j).enough _ u hf

end Catalog
end LocalSylow

end GI.LogSquared.FrameRAM
end

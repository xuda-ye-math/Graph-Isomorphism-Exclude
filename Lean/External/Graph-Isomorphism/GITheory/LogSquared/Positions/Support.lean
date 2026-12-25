module

public import GITheory.LogSquared.Positions.SmallDimension

@[expose] public section

/-!
# Movement pays for every named position on which the subgroup acts nontrivially
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)
variable [Fintype I]

def active (Y : Subgroup G) (i : I) : Prop :=
  ∃ g ∈ Y, ∃ v, (A.action i).act g v ≠ v

omit [Fintype I] in
theorem active_iff (Y : Subgroup G) (i : I) :
    A.active Y i ↔ 0 < Movement.amount (A.action i) Y := by
  rw [Nat.pos_iff_ne_zero,ne_eq,Movement.trivial_iff]
  simp only [active,not_forall]
  constructor <;> rintro ⟨g,hg,v,hv⟩ <;> exact ⟨g,hg,v,hv⟩

open scoped Classical in
def support (Y : Subgroup G) := Finset.univ.filter (A.active Y)

theorem support_le (Y : Subgroup G) : (A.support Y).card ≤ A.movement Y := by
  classical
  calc
    _ = ∑ _i ∈ A.support Y, 1 := by simp
    _ ≤ ∑ i ∈ A.support Y, Movement.amount (A.action i) Y :=
      Finset.sum_le_sum fun i hi => (A.active_iff Y i).mp (Finset.mem_filter.mp hi).2
    _ ≤ A.movement Y := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable [∀ i, Fintype (A.V i)] [∀ i, Fintype (A.covectors i)]

def catalogue : A.Catalogue where
  vectors := Finset.univ.toList
  forms := Finset.univ.toList
  listed _ := by simp
  full _ := by simp
  vectors_le := by rw [Finset.length_toList,Finset.card_univ,Nat.card_eq_fintype_card]
  forms_le := by rw [Finset.length_toList,Finset.card_univ,Nat.card_eq_fintype_card]

end Named

end GI.LogSquared.Positions
end


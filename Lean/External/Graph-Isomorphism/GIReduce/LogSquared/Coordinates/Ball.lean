module

public import GITheory.Group.Services.Search.Small
public import GITheory.Group.Maps.Derived
public import GITheory.LogSquared.Classical.Walk

@[expose] public section

/-! # Descending commutator balls in a perfect cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

namespace Peel
open scoped commutatorElement
open GI.LogSquared.Classical

variable {G : Type} [Group G] [DecidableEq G] (s : List G)

def ball (n : ℕ) := Service.elements (NormalList.commutators s s) n

theorem bound [Finite G] (n : ℕ) : (ball s n).length ≤ Nat.card G :=
  (Service.elements_bound _ n).trans (Subgroup.card_le_card_group _)

theorem start [Finite G] [h : Group.IsPerfect G] (hs : ∀ x, x ∈ s) (g : G) :
    g ∈ ball s (Nat.card G) := by
  rw [ball,Service.elements_iff _ (Subgroup.card_le_card_group _)]
  suffices H : (⊤ : Subgroup G) ≤ listGroup (NormalList.commutators s s) from H (Subgroup.mem_top g)
  rw [← h.commutator_eq_top,commutator_eq_closure,Subgroup.closure_le]
  intro z hz
  obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hz
  exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨x,hs x,List.mem_map.mpr ⟨y,hs y,rfl⟩⟩)

omit [DecidableEq G] in
theorem letter {a : G} (ha : a ∈ Sift.letters (NormalList.commutators s s)) :
    ∃ x y : G, a = ⁅x,y⁆ := by
  have one {z : G} (hz : z ∈ NormalList.commutators s s) : ∃ x y : G, z = ⁅x,y⁆ := by
    obtain ⟨x,_,hy⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,y,rfl⟩
  rcases List.mem_append.mp ha with h|h
  · exact one h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,y,rfl⟩ := one hz
  exact ⟨y,x,commutatorElement_inv x y⟩

theorem previous {n : ℕ} {g : G} (h : g ∈ ball s (n+1)) :
    ∃ x y : G, g * ⁅x,y⁆ ∈ ball s n := by
  unfold ball Service.elements at h
  rw [Sift.stages] at h
  rcases List.mem_append.mp ((Sift.prune_sublist _ _ _).subset h) with h|h
  · exact ⟨1,1,by simpa [ball,Service.elements] using h⟩
  obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  obtain ⟨x,y,rfl⟩ := letter s ha
  exact ⟨y,x,by rw [← commutatorElement_inv x y,mul_inv_cancel_right]; exact hr⟩

end Peel

end GI.LogSquared.Coordinates.Native
end

module

public import GITheory.Group.Splitting.Pairs

@[expose] public section

/-!
# Halving the number of unresolved pairs

Average the integer count over the entire group, then choose a translate
attaining at most the average. The estimate concerns the size of a base,
so the proof need not enumerate the group algorithmically.
-/

namespace GI.Splitting

open Equiv Primitive
open scoped Classical

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}

theorem translated (s t : Finset X) (g : H) :
    unresolved H (t ∪ s.image g.val.symm) ⊆
    (unresolved H t).filter (fun p => transport H p g ∈ unresolved H s) := by
  intro p hp
  obtain ⟨hne,h,hh,he⟩ := (unresolved_iff H _ p).mp hp
  apply Finset.mem_filter.mpr
  refine ⟨(unresolved_iff H _ p).mpr
    ⟨hne,h,fun x hx => hh x (Finset.mem_union_left _ hx),he⟩,?_⟩
  apply (unresolved_iff H _ _).mpr
  refine ⟨g.val.injective.ne hne,g*h*g⁻¹,?_,?_⟩
  · intro x hx
    have h₁ := hh _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g.val.symm hx))
    change g.val (h.val (g.val.symm x)) = x
    rw [h₁,g.val.apply_symm_apply]
  · change g.val (h.val (g.val.symm (g.val p.1))) = g.val p.2
    rw [g.val.symm_apply_apply,he]

variable [Fintype H]

theorem half_one (hd : Double H) {s : Finset X} (hs : Balanced H s)
    (p : X × X) (hp : p.1 ≠ p.2) :
    2 * (∑ g : H, if transport H p g ∈ unresolved H s then (1 : ℕ) else 0) ≤
      Fintype.card H := by
  let D := (Finset.univ : Finset X).offDiag
  have hD : 0 < D.card := Finset.card_pos.mpr
    ⟨p,Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hp⟩⟩
  apply Nat.le_of_mul_le_mul_left _ hD
  have hu := proportional _ (uniform_pairs H hd hp)
    (show unresolved H s ⊆ D from Finset.filter_subset _ _)
  rw [mul_left_comm, hu, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (few_pairs H hs)

theorem halve (hd : Double H) {s : Finset X} (hs : Balanced H s) (t : Finset X) :
    ∃ g : H, 2 * (unresolved H (t ∪ s.image g.val.symm)).card ≤ (unresolved H t).card := by
  have he : ∑ g : H, 2 * (unresolved H (t ∪ s.image g.val.symm)).card ≤
      ∑ _ : H, (unresolved H t).card := by
    calc
      _ ≤ ∑ g : H, 2 * ((unresolved H t).filter
          (fun p => transport H p g ∈ unresolved H s)).card :=
        Finset.sum_le_sum fun g _ => Nat.mul_le_mul_left _ (Finset.card_le_card (translated s t g))
      _ = ∑ p ∈ unresolved H t, 2 *
          (∑ g : H, if transport H p g ∈ unresolved H s then (1 : ℕ) else 0) := by
        simp only [Finset.card_filter, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ _ ∈ unresolved H t, Fintype.card H :=
        Finset.sum_le_sum fun p hp => half_one hd hs p ((unresolved_iff H t p).mp hp).1
      _ = _ := by simp [mul_comm]
  obtain ⟨g,_,hg⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  exact ⟨g,hg⟩

end
end GI.Splitting

module

public import GITheory.Group.Primitive.Order

@[expose] public section

/-!
# Support of a commutator

If two permutations disagree on the order of application at z, then z,
the first image, or the second image belongs to their common support.
-/

namespace GI.Splitting

open Equiv Primitive
open scoped commutatorElement

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}

theorem support_bracket (a b : Perm X) :
    ⁅a,b⁆.support.card ≤ 3 * (a.support ∩ b.support).card := by
  let I := a.support ∩ b.support
  have hs : ⁅a,b⁆.support ⊆ I ∪ I.image b ∪ I.image (b * a) := by
    intro x hx
    obtain ⟨z,rfl⟩ := (b*a).surjective x
    have hn : a (b z) ≠ b (a z) := by
      simpa [Perm.mem_support,commutatorElement_def] using hx
    change b (a z) ∈ _
    by_cases ha : a z = z
    · rw [ha] at hn ⊢
      have hb : b z ≠ z := by intro h; apply hn; rw [h,ha]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Perm.mem_support.mpr hn,Perm.apply_mem_support.mpr (Perm.mem_support.mpr hb)⟩))
    by_cases hb : b z = z
    · rw [hb] at hn
      have h : a z ∈ I := Finset.mem_inter.mpr
        ⟨Perm.apply_mem_support.mpr (Perm.mem_support.mpr ha),Perm.mem_support.mpr hn.symm⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b h))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (b*a)
        (Finset.mem_inter.mpr ⟨Perm.mem_support.mpr ha,Perm.mem_support.mpr hb⟩))
  refine (Finset.card_le_card hs).trans ?_
  have h1 := Finset.card_union_le I (I.image b)
  have h2 := Finset.card_union_le (I ∪ I.image b) (I.image (b*a))
  have h3 : (I.image b).card ≤ I.card := Finset.card_image_le
  have h4 : (I.image (b*a)).card ≤ I.card := Finset.card_image_le
  change _ ≤ 3*I.card
  omega

theorem support_four (hd : Double H) (hna : ¬ alternatingGroup X ≤ H)
    {a : Perm X} (ha : a ∈ H) (hn : a ≠ 1) : 4 ≤ a.support.card := by
  have ht : MulAction.IsMultiplyPretransitive H X 2 :=
    MulAction.is_two_pretransitive_iff.mpr (fun h h' => hd h h')
  have hp := MulAction.isPreprimitive_of_is_two_pretransitive ht
  have h2 : a.support.card ≠ 2 := by
    intro h
    have he := Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hp a
      (Perm.card_support_eq_two.mp h) ha
    exact hna (he.symm ▸ le_top)
  have h3 : a.support.card ≠ 3 := fun h => hna
    (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp
      (card_support_eq_three_iff.mp h) ha)
  have := Perm.two_le_card_support_of_ne_one hn
  omega

end GI.Splitting

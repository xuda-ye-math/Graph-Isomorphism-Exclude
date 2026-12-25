module

public import GITheory.Group.Primitive.Distance

@[expose] public section

/-!
# Crossing edges of a pair color

At any root w, every other letter is incident to an edge whose two
ends have distinct colors from w. Otherwise its color class would be
closed under the connected orbital. Counting these incidences gives
a lower bound for valency times distance.
-/

namespace GI.Primitive

open Equiv
open scoped Classical

variable {X : Type*} {H : Subgroup (Perm X)} {a b : X}

def crossing (H : Subgroup (Perm X)) (a b w : X) (p : X × X) : Prop :=
  pair H a b p.1 p.2 ∧ ¬ same H w p.1 p.2

theorem incident (hp : (action H).Primitive) (hab : a ≠ b) {w y : X} (hy : y ≠ w) :
    ∃ p : X × X, crossing H a b w p ∧ (y = p.1 ∨ y = p.2) := by
  by_contra hnone
  have local_step (u v : X) (hr : pair H a b u v ∨ pair H a b v u)
      (hu : same H w y u) : same H w y v := by
    obtain ⟨g,hw,rfl⟩ := hu
    let z := g.val.symm v
    have hz : same H w y z := by
      by_contra hne
      rcases hr with h | h
      · have he : pair H a b y z := by
          rw [pair_move g a b y z]
          simpa only [z, Equiv.apply_symm_apply] using h
        exact hnone ⟨(y,z),⟨he,hne⟩,Or.inl rfl⟩
      · have he : pair H a b z y := by
          rw [pair_move g a b z y]
          simpa only [z, Equiv.apply_symm_apply] using h
        exact hnone ⟨(z,y),⟨he,fun k => hne (same_symm k)⟩,Or.inr rfl⟩
    obtain ⟨k,hkw,hky⟩ := hz
    exact ⟨g * k, by
      rw [Subgroup.coe_mul, Perm.mul_apply, hkw, hw], by
      rw [Subgroup.coe_mul, Perm.mul_apply, hky]
      exact g.val.apply_symm_apply _⟩
  have h := pair_constant hp hab (same H w y)
    (fun u v h => ⟨local_step u v (Or.inl h),local_step v u (Or.inr h)⟩) y w
  exact hy (same_root (h.mp same_refl))

variable [Fintype X]

theorem crossing_bound (hp : (action H).Primitive) (hab : a ≠ b) (w : X) :
    Fintype.card X - 1 ≤ count (crossing H a b w) * 2 := by
  let P := crossing H a b w
  let R := fun (p : X × X) (y : X) => P p ∧ (y = p.1 ∨ y = p.2)
  have ht : Fintype.card X - 1 = count (fun y => y ≠ w) :=
    Nat.sub_eq_of_eq_add (count_ne w).symm
  rw [ht]
  refine (count_of_covered R (fun _ hy => incident hp hab hy)).trans ?_
  rw [← weighted_count]
  apply Finset.sum_le_sum
  intro p _
  change count (fun y => P p ∧ (y = p.1 ∨ y = p.2)) ≤ if P p then 2 else 0
  rw [guarded_count]
  split
  · exact (count_union (fun y => y = p.1) (fun y => y = p.2)).trans
      (by rw [count_eq, count_eq])
  · exact le_rfl

theorem valency_distance (hp : (action H).Primitive) (hab : a ≠ b) :
    Fintype.card X - 1 ≤ 2 * valency H a b * distance H a b := by
  have := hp.nontrivial
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := X))
  rw [← sum_const_card]
  refine (Finset.sum_le_sum (fun w _ => crossing_bound hp hab w)).trans ?_
  have hcol (p : X × X) : count (fun w => crossing H a b w p) =
      if pair H a b p.1 p.2 then distance H a b else 0 := by
    unfold crossing
    rw [guarded_count]
    split
    · exact distance_pair ‹_›
    · rfl
  rw [← Finset.sum_mul, count_swap (crossing H a b)]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => hcol p)
  rw [he, weighted_count (fun p : X × X => pair H a b p.1 p.2), pair_card hp]
  ring_nf
  exact le_rfl

end GI.Primitive

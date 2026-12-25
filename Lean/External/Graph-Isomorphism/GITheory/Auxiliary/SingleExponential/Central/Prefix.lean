module

public import GITheory.Auxiliary.SingleExponential.Central.Inside

@[expose] public section

/-!
# A path of narrow cuts

Complete one independent domain at a time. At a partial prefix the only
recursive index paid is for the domain in progress. Even using just the
half-size bound, the exponent is at most twice the initial forest budget.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Cut

open Equiv GI.Position.Batches.Mixed Forest

variable {X : Type} [DecidableEq X] {A B D : Finset X} {H K : Subgroup (Perm X)}

variable [Fintype X]

theorem append (h : Independent H B) (hd : Independent H D) (he : Disjoint D B)
    (hk : H ≤ K) (hw : H.relIndex K ≤ 2 ^ (242 * Fintype.card X))
    (hb : 2 * B.card ≤ Fintype.card X) (hr : Reach K D)
    {C : Finset B} (hc : Reach (action h).range C) : Reach K (D ∪ expand C) := by
  induction hc with
  | empty => simpa [expand] using hr
  | @add C x _ hx ha ih =>
    have hx' : x.val ∉ D ∪ expand C := by
      rw [Finset.mem_union,coe_mem]
      exact not_or.mpr ⟨Finset.disjoint_right.mp he x.property,hx⟩
    have e : D ∪ expand (insert x C) = insert x.val (D ∪ expand C) := by
      simp [expand]
    exact e.symm ▸ ih.add hx' (e ▸ lift_good h _ hd he hk hw hb ha)

omit [Fintype X] in
theorem expand_univ (B : Finset X) : expand (Finset.univ : Finset B) = B := by
  apply Finset.Subset.antisymm (expand_le _)
  intro x hx
  exact (coe_mem _ ⟨x,hx⟩).mpr (Finset.mem_univ _)

theorem assemble (P : Pieces H) (hk : H ≤ K) (hw : H.relIndex K ≤ 2 ^ (242 * Fintype.card X))
    (hr : ∀ B, ∀ hB : B ∈ P.sets, Reach (action (P.independent B hB)).range Finset.univ)
    (U : Finset (Finset X)) (hu : U ⊆ P.sets) : Reach K (U.biUnion id) := by
  induction U using Finset.induction_on with
  | empty => simpa using (Reach.empty (K := K))
  | @insert B U hB ih =>
    obtain ⟨hb,hu⟩ := Finset.insert_subset_iff.mp hu
    have hi := P.whole_independent (P.whole_union hu)
    have he : Disjoint (U.biUnion id) B := by
      apply Finset.disjoint_left.mpr
      intro x hx
      obtain ⟨d,hd,hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (P.separate.disjoint (hu hd) hb
        (fun e => hB (e ▸ hd))) hx
    have hs := P.small B hb
    have a := append (P.independent B hb) hi he hk hw (by omega) (ih hu) (hr B hb)
    rw [expand_univ] at a
    rw [Finset.biUnion_insert,id_eq,Finset.union_comm]
    exact a

theorem full {X : Type} [DecidableEq X] [Fintype X] (K : Subgroup (Perm X)) : Reach K Finset.univ := by
  have ha : K ≤ (Tree.star X).aut := by rw [Tree.aut_star]; exact le_top
  obtain ⟨T,H,hk,ht⟩ := Tree.normalize ha
  have hw : H.relIndex K ≤ 2 ^ (242 * Fintype.card X) :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (hk.charge.trans
      (Nat.pow_le_pow_right (by decide) ((Tree.star X).cap K)))
  by_cases h : H = ⊥
  · suffices ∀ A, Reach K A from this _
    intro A
    induction A using Finset.induction_on with
    | empty => exact .empty
    | @insert x A hx ih =>
      refine ih.add hx (good_of hk.group (Independent.pointwise ?_) (hw.trans
        (Nat.pow_le_pow_right (by decide) (by omega))))
      intro g hg y _
      rw [h,Subgroup.mem_bot] at hg
      rw [hg]
      rfl
  obtain ⟨_,_,⟨P⟩⟩ := ht.parts h
  rw [← P.full]
  apply assemble P hk.group hw _ _ (Finset.Subset.refl _)
  intro B hB
  exact full _
termination_by Fintype.card X
decreasing_by
  rw [Fintype.card_coe]
  have := P.small B hB
  have := Finset.card_pos.mpr (P.separate.nonempty _ hB)
  omega

end GI.Auxiliary.SingleExponential.Central.Cut

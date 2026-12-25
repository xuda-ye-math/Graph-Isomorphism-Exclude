module

public import GITheory.Auxiliary.SingleExponential.Forest.Normalize
public import GITheory.Auxiliary.SingleExponential.Forest.ShortLift

@[expose] public section

/-!
# An exponential-index subgroup generated on small supports

At a finished forest, the local corrections on each aligned class can
be made using short permutations. Correct one class at a time. The top
vertices cover every moved letter, so the result is the entire group.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Tree.Finished

variable {T : Tree X} {H : Subgroup (Perm X)} (h : T.Finished H)

theorem local_match (u : T.tops H) (g : H) :
    ∃ k ∈ shortGroup H.subtype, (∀ x ∈ h.crown.area u, k.val x = g.val x) ∧
      ∀ x ∉ h.crown.area u, k.val x = x := by
  let R := h.crown
  let B := R.fibers u (h.thin u)
  have hi := R.independent h.thin h.full
  have hm : R.Largest u := fun v hv => (hv (hi v)).elim
  have hp : ∀ i, Group.IsPerfect (B.coord i).range :=
    fun i => ((R.fiber_reduced _ _).series R.valid i).perfect
  have hw : R.thickness u ^ 2 ≤ Fintype.card X := by
    refine (h.thin u).le.trans ((Nat.le_mul_of_pos_right _ (R.width_pos u)).trans ?_)
    rw [← R.volume]
    exact Finset.card_le_univ _
  rw [← R.fibers_domain u (h.thin u)]
  exact B.short_match (h.full u) (R.outside_top u h.thin hm) (fun i => (R.size_tile u i).le) hw g

include h in
theorem short : shortGroup H.subtype = ⊤ := by
  apply top_unique
  intro g _
  have partial_match (s : Finset (T.tops H)) :
      ∃ k ∈ shortGroup H.subtype, ∀ u ∈ s, ∀ x ∈ u.val, k.val x = g.val x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,Subgroup.one_mem _,by simp⟩
    | @insert u s _ ih =>
      obtain ⟨k,hk,hs⟩ := ih
      obtain ⟨v,hv,hi,ho⟩ := h.local_match u (k⁻¹*g)
      refine ⟨k*v,Subgroup.mul_mem _ hk hv,?_⟩
      intro w hw x hx
      change k.val (v.val x) = _
      by_cases he : x ∈ h.crown.area u
      · rw [hi x he]
        exact k.val.apply_symm_apply _
      rw [ho x he]
      exact hs w ((Finset.mem_insert.mp hw).resolve_left
        (fun e => he (h.crown.self_le u (e ▸ hx)))) x hx
  obtain ⟨k,hk,he⟩ := partial_match Finset.univ
  suffices k = g from this ▸ hk
  apply Subtype.ext
  ext x
  by_contra hn
  have hx : (k⁻¹*g).val x ≠ x := by
    change k.val.symm (g.val x) ≠ x
    rwa [Ne,k.val.symm_apply_eq,eq_comm]
  obtain ⟨u,hu,hxu⟩ := T.top_covers h.crown.valid (k⁻¹*g).property hx
  exact hn (he ⟨u,hu⟩ (Finset.mem_univ _) x hxu)

end Tree.Finished

theorem short_index {G : Type*} [Group G] (π : G →* Perm X) (hinj : Function.Injective π) :
    (shortGroup π).index ≤ 2 ^ (242 * Fintype.card X) := by
  have ha : π.range ≤ (Tree.star X).aut := by rw [Tree.aut_star]; exact le_top
  obtain ⟨U,K,hk,h⟩ := Tree.finish ha
  have hs : shortGroup K.subtype ≤ ((shortGroup π).map π).comap K.subtype := by
    rw [shortGroup,Subgroup.closure_le]
    intro k hshort
    obtain ⟨g,hg⟩ := hk.group k.property
    refine ⟨g,Subgroup.subset_closure ?_,hg⟩
    change (π g).support.card ^ 2 ≤ _
    rw [hg]
    exact hshort
  rw [h.short] at hs
  have ht : K ≤ (shortGroup π).map π := fun k h => hs (Subgroup.mem_top (⟨k,h⟩ : K))
  rw [← Subgroup.comap_map_eq_self_of_injective hinj (shortGroup π),Subgroup.index_comap]
  exact (Subgroup.relIndex_le_of_le_left ht (by rw [Subgroup.relIndex]; exact Subgroup.index_ne_zero)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (hk.charge.trans
      (Nat.pow_le_pow_right (by decide) ((Tree.star X).cap π.range))))

end GI.Auxiliary.SingleExponential.Forest

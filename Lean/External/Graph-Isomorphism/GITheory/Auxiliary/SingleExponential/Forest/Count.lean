module

public import GITheory.Auxiliary.SingleExponential.Forest.Tree
public import GITheory.Auxiliary.SingleExponential.Forest.Wide

@[expose] public section

/-!
# Counting vertices and excess arity

Each vertex has at most one parent. Summing the excess of the number
of children over one at every internal vertex uses at most one unit
per letter. Every internal vertex costs at least one such unit.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

variable {X : Type*} [Fintype X] [DecidableEq X] (T : Tree X)
  {u v w : Finset X}

theorem unique_parent (hu : u ∈ T.nodes) (hw : w ∈ T.nodes)
    (hvu : v ∈ T.children u) (hvw : v ∈ T.children w) : u = w := by
  obtain ⟨hv,hvu,hmu⟩ := T.child.mp hvu
  obtain ⟨_,hvw,hmw⟩ := T.child.mp hvw
  obtain ⟨x,hx⟩ := T.inhabited v hv
  rcases T.nested u hu w hw _ (hvu.1 hx) (hvw.1 hx) with h|h
  · by_contra he
    exact hvu.2 (hmw _ hu hvu.1 (lt_of_le_of_ne h he))
  by_contra he
  exact hvw.2 (hmu _ hw hvw.1 (lt_of_le_of_ne h (Ne.symm he)))

theorem parents : (↑T.nodes : Set (Finset X)).PairwiseDisjoint T.children :=
  fun _ hu _ hw h => Finset.disjoint_left.mpr fun _ hv hv' =>
    h (T.unique_parent hu hw hv hv')

theorem edges : ∑ u ∈ T.nodes, (T.children u).card ≤ T.nodes.card := by
  rw [← Finset.card_biUnion T.parents]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hv
  exact (T.child.mp hu).1

def excess (u : Finset X) := (T.children u).card - 1

omit [DecidableEq X] in
theorem leaves :
    (∑ u ∈ T.nodes, if u.card = 1 then 1 else 0) ≤ Fintype.card X := by
  classical
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]
  let s := (Finset.univ : Finset X).image fun x => ({x} : Finset X)
  refine (Finset.card_le_card (t := s) ?_).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  intro u hu
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hu).2
  exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

theorem total : ∑ u ∈ T.nodes, T.excess u ≤ Fintype.card X := by
  have h : (∑ u ∈ T.nodes, (T.excess u + 1)) ≤
      ∑ u ∈ T.nodes, ((T.children u).card + if u.card = 1 then 1 else 0) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hp := Finset.card_pos.mpr (T.inhabited _ hu)
    by_cases he : u.card = 1
    · simp [excess,T.small he.le,he]
    have := T.arity (u := u) (by omega)
    rw [ite_eq_right he]
    unfold excess
    omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at h
  have := T.edges
  have := T.leaves
  omega

theorem count : T.nodes.card ≤ 2 * Fintype.card X := by
  have h : (∑ _ ∈ T.nodes, 1) ≤
      ∑ u ∈ T.nodes, (T.excess u + if u.card = 1 then 1 else 0) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hp := Finset.card_pos.mpr (T.inhabited _ hu)
    by_cases he : u.card = 1
    · simp [he]
    have := T.arity (u := u) (by omega)
    rw [ite_eq_right he]
    unfold excess
    omega
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one,Finset.sum_add_distrib] at h
  have := T.total
  have := T.leaves
  omega

end GI.Auxiliary.SingleExponential.Forest.Tree

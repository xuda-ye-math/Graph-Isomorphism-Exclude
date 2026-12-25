module

public import GITheory.Position.Price.Branch
public import GITheory.Position.Improved

@[expose] public section

/-!
# Summing residual costs over the entire forest

Distinct parents have disjoint child lists. Summing the local balance
therefore spends each child reserve at most once. Every leaf accounts
for one distinct position, even in a forest with many orbits.
-/

noncomputable section
namespace GI.Position.Forest

open Price

variable {S X ι : Type*} [Group S] {D : Slots S X} (F : Forest D ι)

def arity (i : ι) := (F.region i).card

def order (i : ι) := (F.obs i).size ⊤

structure Pricing (w : ι → ℕ) (t : ℕ) where
  child : ι → Finset ι
  unique : ∀ i j, i ≠ j → Disjoint (child i) (child j)
  rows : ∀ i, (F.arity i = 1 ∧ F.order i ≤ 2^t ∧ w i ≤ 1) ∨
    ∃ e, 2 ≤ (child i).card ∧ 0 < e ∧ F.arity i = (child i).card*e ∧
      (∀ j ∈ child i, F.arity j = e) ∧ F.order i ≤ (child i).card.factorial ∧
      Cases t (child i).card e (F.order i) (w i)

variable {F} [Fintype ι] [Fintype X] {t : ℕ} {w : ι → ℕ}

theorem leaf_count (F : Forest D ι) :
    (Finset.univ.filter fun i => F.arity i = 1).card ≤ Fintype.card X := by
  classical
  let s := Finset.univ.filter fun i => F.arity i = 1
  have hd : (s : Set ι).PairwiseDisjoint F.region := by
    intro i hi j hj hn
    have hi' : (F.region i).card = 1 := (Finset.mem_filter.mp hi).2
    have hj' : (F.region j).card = 1 := (Finset.mem_filter.mp hj).2
    by_contra h
    rcases F.nested _ _ hn h with h | h <;> have := Finset.card_lt_card h <;> omega
  have hsum := Finset.card_le_univ (s.biUnion F.region)
  rw [Finset.card_biUnion hd] at hsum
  have he : ∑ i ∈ s, (F.region i).card = s.card := by
    rw [Finset.sum_congr (show s = s from rfl) (f := fun i => (F.region i).card) (g := fun _ => 1) (fun i hi => (Finset.mem_filter.mp hi).2)]
    simp
  exact he.ge.trans hsum

namespace Pricing

variable (P : F.Pricing w t)

omit [Fintype ι] in
theorem local_price (h : Fintype.card X ≤ 2^t) (i : ι) :
    bits t (w i) (F.order i) + reserve t (F.arity i) ≤
      (if F.arity i = 1 then 245*t else 0) + ∑ j ∈ P.child i, reserve t (F.arity j) := by
  rcases P.rows i with ⟨hi,hq,hw⟩ | ⟨e,ha,he,hm,hs,hq,hc⟩
  · rw [hi, ite_eq_left rfl]
    exact (leaf_price hq hw).trans (Nat.le_add_right _ _)
  · have hsize : (P.child i).card * e ≤ 2^t := by
      rw [← hm]
      exact (Finset.card_le_univ (F.region i)).trans h
    refine le_trans ?_ (Nat.le_add_left _ _)
    have heq : ∑ j ∈ P.child i, reserve t (F.arity j) = (P.child i).card * reserve t e := by
      rw [Finset.sum_congr rfl (g := fun _ => reserve t e)
        (fun j hj => congrArg (reserve t) (hs j hj)), Finset.sum_const, smul_eq_mul]
    rw [heq,hm]
    exact branch_price ha he hsize hq hc

include P in
theorem count (h : Fintype.card X ≤ 2^t) :
    (∑ i, bits t (w i) (F.order i)) ≤ 245*t * Fintype.card X := by
  classical
  have hd : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint P.child :=
    fun i _ j _ => P.unique i j
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => P.local_price h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_biUnion hd,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hs
  have hu := Finset.sum_le_sum_of_subset (f := fun i => reserve t (F.arity i))
    (Finset.subset_univ (Finset.univ.biUnion P.child))
  have hl := Nat.mul_le_mul_right (245*t) F.leaf_count
  rw [Nat.mul_comm (Fintype.card X)] at hl
  exact Nat.le_of_add_le_add_right (hs.trans (Nat.add_le_add hl hu))

end Pricing
end GI.Position.Forest

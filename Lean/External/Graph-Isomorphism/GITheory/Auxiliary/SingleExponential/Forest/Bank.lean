module

public import GITheory.Auxiliary.SingleExponential.Forest.Global

@[expose] public section

/-!
# The retained normalization bank

All three reserves are computed from the current subgroup and the same
laminar family. Together they cost at most 242 units per original letter.
Refining the tree, shrinking the group or combining both operations never
increases this amount. A supplied cut needs no assumption on its index.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X]
  (T : Tree X) (H : Subgroup (Perm X))

def broad := 4 * ∑ u ∈ T.tops H, wide u.card

def support := 36 * (∑ u ∈ T.tops H, u.card^2) / Fintype.card X

def bank := T.localBank H + T.broad H + T.support H

theorem separate : Separate (T.tops H) :=
  ⟨fun _ hu => T.inhabited _ (T.top_node hu),T.top_disjoint⟩

theorem broad_cap : T.broad H ≤ 4 * Fintype.card X := by
  apply Nat.mul_le_mul_left
  exact (Finset.sum_le_sum (s := T.tops H) fun u _ => Nat.sub_le u.card _).trans (T.top_sum H)

theorem support_cap : T.support H ≤ 36 * Fintype.card X := by
  have h : ∑ u ∈ T.tops H, u.card^2 ≤ Fintype.card X * Fintype.card X := by
    calc
      _ ≤ ∑ u ∈ T.tops H, Fintype.card X * u.card :=
        Finset.sum_le_sum fun u _ => by rw [pow_two]; exact Nat.mul_le_mul_right _ (Finset.card_le_univ u)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (T.top_sum H)
  unfold support
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h

theorem cap : T.bank H ≤ 242 * Fintype.card X := by
  have := T.local_cap H
  have := T.broad_cap H
  have := T.support_cap H
  unfold bank
  omega

namespace Refines

variable {T H} {U : Tree X} {K : Subgroup (Perm X)} (h : T.Refines H U K)
include h

theorem fits : Fits (U.tops K) (T.tops H) :=
  fun _ hv => h.old_ancestor (U.mem_tops.mp hv).1

theorem broad_mono : U.broad K ≤ T.broad H :=
  Nat.mul_le_mul_left _ (h.fits.sum_wide (T.separate H) (U.separate K))

theorem support_mono : U.support K ≤ T.support H :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (h.fits.sum_square (T.separate H) (U.separate K)))

theorem retained_cost : U.bank K + (U.nodes \ T.nodes).card ≤ T.bank H := by
  have := h.local_mono
  have := h.broad_mono
  have := h.support_mono
  unfold bank
  omega

theorem mono : U.bank K ≤ T.bank H := le_trans (Nat.le_add_right _ _) h.retained_cost

theorem strict (he : U.nodes ≠ T.nodes) : U.bank K < T.bank H := by
  have hl := Finset.card_lt_card (lt_of_le_of_ne h.retained (Ne.symm he))
  have := Finset.card_sdiff_add_card_eq_card h.retained
  have := h.retained_cost
  omega

theorem charge {p q : Finset (Finset X)} (hp : p ⊆ T.active H) (he : p ⊆ U.idle K)
    (hq : q ⊆ T.odd H) (hd : Disjoint q (U.odd K)) :
    U.bank K + 194 * (∑ u ∈ p, U.excess u) + q.card ≤ T.bank H := by
  have := h.local_drop hp he hq hd
  have := h.broad_mono
  have := h.support_mono
  unfold bank
  omega

end Refines
end GI.Auxiliary.SingleExponential.Forest.Tree

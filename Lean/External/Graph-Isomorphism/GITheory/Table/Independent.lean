module

public import GITheory.Table.AlignedWreath

@[expose] public section

/-!
# Generators for a matched table

Local stabilizers supply the base kernel. Each accessible pair of rows
supplies a single lift of the transposition of those rows. In a nontrivial
outer permutation such a transposition can shorten the support, so these
two kinds of generators suffice.
-/

namespace GI.Tables

variable {G : Type} [Group G] {n : ℕ} {T : Table G (Fin n)}

def exchange (i j : Fin n) (a : G) : Wreath G (Fin n) :=
  ⟨fun k => if k = i then a else if k = j then a⁻¹ else 1, Equiv.swap i j⟩

namespace Frame

variable (f : Frame T) {i j : Fin n} {a : G}

theorem exchange_mem (h : f.Link i j a) : exchange i j a ∈ f.independent := by
  intro k
  change f.Link k ((Equiv.swap i j)⁻¹ k) (if k = i then a else if k = j then a⁻¹ else 1)
  rw [Equiv.swap_inv]
  split
  · subst k
    rwa [Equiv.swap_apply_left]
  rename_i hi
  split
  · subst k
    rw [Equiv.swap_apply_right]
    exact f.inverse h
  rename_i hj
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  exact f.identity _

theorem single_mem (h : f.Link i i a) :
    Wreath.singleMap G (Fin n) i a ∈ f.independent := by
  intro k
  change f.Link k k (Pi.mulSingle (M := fun _ => G) i a k)
  by_cases hk : k = i
  · subst k
    rwa [Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne hk]
  exact f.identity _

theorem independent_le (K : Subgroup (Wreath G (Fin n)))
    (hs : ∀ i a, f.Link i i a → Wreath.singleMap G (Fin n) i a ∈ K)
    (ht : ∀ i j, (∃ a, f.Link i j a) →
      ∃ z ∈ f.independent, z ∈ K ∧ z.outer = Equiv.swap i j) :
    f.independent ≤ K := by
  intro w hw
  rw [f.independent_iff] at hw
  induction he : w.outer.support.card using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    by_cases ho : w.outer = 1
    · have hbase : w.base ∈ K.comap (Wreath.baseMap G (Fin n)) := by
        apply Subgroup.pi_mem_of_mulSingle_mem
        intro i
        exact hs i (w.base i) (by simpa only [ho, inv_one, Equiv.Perm.one_apply] using hw i)
      have heq : w = Wreath.baseMap G (Fin n) w.base := Wreath.ext rfl ho
      exact heq.symm ▸ (show Wreath.baseMap G (Fin n) w.base ∈ K from hbase)
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Equiv.Perm.support_eq_empty_iff.mp ho)
    have he' := hw (w.outer i)
    rw [show w.outer⁻¹ (w.outer i) = i from w.outer.symm_apply_apply i] at he'
    obtain ⟨z, hz, hzK, hswap⟩ := ht i (w.outer i) ⟨_, f.inverse he'⟩
    have hm : (z * w).outer.support.card < k := by
      rw [← he, Wreath.mul_outer, hswap]
      exact Equiv.Perm.card_support_swap_mul (Equiv.Perm.mem_support.mp hi)
    have hzw := ih _ hm (w := z * w) (f.independent.mul_mem hz hw) rfl
    exact (K.mul_mem_cancel_left hzK).mp hzw

end Frame

end GI.Tables

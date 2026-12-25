module

public import GITheory.Bound.Cyclic.Powers
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

/-!
# Separating a cyclic section of a permutation group

For a cyclic subgroup in a quotient of a degree-s permutation group,
test powers with positive exponents through s + 1. These subgroups
intersect trivially. To see this, take a lift of a generator of the
cyclic subgroup. If a nonidentity element were in all the subgroups,
division by its order would give a shorter period for the lift at
every point. The extra exponent makes the test nonempty at degree zero.
-/

namespace GI.Faithful.Powers

variable {n : ℕ} {G : Type} [Group G] [Finite G]

open Function

theorem period {σ : Equiv.Perm (Fin n)} (i : Fin n) :
    0 < minimalPeriod σ i ∧ minimalPeriod σ i ≤ n ∧ minimalPeriod σ i ∣ orderOf σ := by
  have h : IsPeriodicPt σ (orderOf σ) i := by
    rw [IsPeriodicPt,← Equiv.Perm.coe_pow,pow_orderOf_eq_one]
    rfl
  exact ⟨minimalPeriod_pos_of_mem_periodicPts ⟨_,orderOf_pos _,h⟩,
    minimalPeriod_le_card.trans (Fintype.card_fin _).le,h.minimalPeriod_dvd⟩

theorem equal_one (σ : Equiv.Perm (Fin n)) (g : G) (hg : orderOf g ∣ orderOf σ)
    (h : ∀ j : ℕ, 0 < j → j ≤ n → j ∣ orderOf σ → g^(orderOf σ / j) = 1) : g = 1 := by
  have hp := orderOf_pos σ
  have ht := orderOf_pos g
  apply orderOf_eq_one_iff.mp
  by_contra hn
  have he : σ ^ (orderOf σ / orderOf g) = 1 := by
    apply Equiv.ext
    intro i
    rw [Equiv.Perm.coe_pow]
    apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
    obtain ⟨ha,hb,hc⟩ := period (σ := σ) i
    rw [Nat.dvd_div_iff_mul_dvd hg,mul_comm]
    exact (Nat.dvd_div_iff_mul_dvd hc).mp (orderOf_dvd_iff_pow_eq_one.mpr (h _ ha hb hc))
  exact (Nat.div_lt_self hp (by omega : 1 < orderOf g)).not_ge
    (orderOf_le_of_pow_eq_one (Nat.div_pos (Nat.le_of_dvd hp hg) ht) he)

theorem separate {H : Subgroup (Equiv.Perm (Fin n))} (π : H →* G)
    (hπ : Surjective π) (A : Subgroup G) [IsCyclic A] (g : G)
    (h : ∀ j : ℕ, 0 < j → j ≤ n + 1 → g ∈ group A j) : g = 1 := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A)
  obtain ⟨x,hx⟩ := hπ a.val
  have he : Nat.card A ∣ orderOf x.val := by
    rw [Subgroup.orderOf_coe,← ha,← Subgroup.orderOf_coe a,← hx]
    exact orderOf_map_dvd π x
  have kills (y : G) (hy : y ∈ A) : y ^ orderOf x.val = 1 := by
    have hh : orderOf y ∣ Nat.card A :=
      (Subgroup.orderOf_coe (⟨y,hy⟩ : A)).symm ▸ orderOf_dvd_natCard (⟨y,hy⟩ : A)
    exact orderOf_dvd_iff_pow_eq_one.mp (hh.trans he)
  have hg : g ∈ A := le A 1 (h 1 (by decide) (by omega))
  apply equal_one x.val g (orderOf_dvd_iff_pow_eq_one.mpr (kills g hg))
  intro j hj hl hd
  obtain ⟨y,hy,rfl⟩ := h j hj (by omega)
  rw [← pow_mul,Nat.mul_div_cancel' hd]
  exact kills y hy

end GI.Faithful.Powers

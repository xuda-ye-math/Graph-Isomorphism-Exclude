module

public import GITheory.Group.Height.Proper.Budget
public import GITheory.FPT.Estimates

@[expose] public section

/-!
# From a fixed automorphism exponent to an outer mass estimate

Using the smaller of the given exponent and the elementary generating
bound absorbs the unit of rounding in the integral logarithm.
-/

namespace GI.Height.Proper

open Simple

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {k : ℕ}

theorem outer_of_power (h : Nat.card (MulAut T) ≤ Nat.card T ^ (k+1)) :
    Nat.card (Outer T) ≤ Nat.card T ^ k := by
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (Simple.inner T)
  rw [← Nat.card_congr
    (show T ≃* Simple.inner T from MonoidHom.ofInjective conj_injective).toEquiv] at he
  rw [pow_succ,he] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.card_pos (α := T))

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem outer_log_bound (h : Nat.card (Outer T) ≤ Nat.card T ^ k) :
    mass (Outer T) ≤ (Nat.log 2 (Nat.card T) + 1) * k := by
  have he := h.trans (Nat.pow_le_pow_left
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card T)).le _)
  rw [← pow_mul] at he
  exact (mass.le_log _).trans ((Nat.log_mono_right he).trans
    (Nat.log_pow (by decide : 1 < 2) _).le)

theorem outer_coefficient (h : ¬ NaturalAlternating T →
    Nat.card (MulAut T) ≤ Nat.card T ^ (k+1)) :
    mass (Outer T) ≤ (k+1) * mass T := by
  by_cases ha : NaturalAlternating T
  · rw [alt_outer ha]
    exact le_trans (mass.pos T) (Nat.le_mul_of_pos_left _ (by omega))
  rw [uncapped ha]
  let m := Nat.log 2 (Nat.card T)
  rcases le_total m k with hs|hs
  · obtain ⟨xs,hg,hb⟩ := log_generators
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card T)).le
    have he := outer_log_bound (outer_of_power (aut_generators xs hg hb))
    exact he.trans (Nat.mul_le_mul_right m (Nat.succ_le_succ hs))
  have he := outer_log_bound (outer_of_power (h ha))
  apply he.trans
  rw [add_mul,add_mul,one_mul,one_mul,mul_comm]
  exact Nat.add_le_add_left hs _

theorem coarse_outer (main : CFSG.Factors) (T : Type)
    [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] :
    mass (Outer T) ≤ 123010 * mass T :=
  (outer_coefficient (T := T) (k := 20281) (by
    intro ha
    rw [show 20281+1 = 20282 by decide]
    exact main.aut_power ha)).trans (Nat.mul_le_mul_right _ (by decide))

namespace Row

variable {I P : Type} [Finite I] [Group P] [Finite P]
    {F : Subgroup P} [F.Normal] {p : I → F →* T} (r : Row p)

include r

theorem coarse_size (main : CFSG.Factors)
    (hc : Subgroup.centralizer (F : Set P) = ⊥) : mass P ≤ 123139 * mass F :=
  r.mass_scaled hc (coarse_outer main T)

end Row
end GI.Height.Proper

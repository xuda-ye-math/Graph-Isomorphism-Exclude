module

public import GITheory.Group.Height.Proper.Orthogonal
public import GITheory.Group.Height.Proper.Unitary
public import GITheory.Group.Classification.Explicit

@[expose] public section

/-!
# A single automorphism exponent for all the explicit models

The estimates here use the group order, independently of any action
degree. The very coarse exceptional estimate will subsequently be
sharpened for the structural task budget.
-/

namespace GI.Simple

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem ProjectiveLinear.aut_power (h : ProjectiveLinear.{0,0} T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 25 := by
  have ho := h.outer regular
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (inner T)
  rw [← Nat.card_congr
    (show T ≃* inner T from MonoidHom.ofInjective conj_injective).toEquiv] at he
  rw [he,pow_succ]
  exact Nat.mul_le_mul_right _ ho

omit [Group.IsPerfect T] in
private theorem raise_bound {m n : ℕ}
    (h : Nat.card (MulAut T) ≤ Nat.card T ^ m) (h' : m ≤ n) :
    Nat.card (MulAut T) ≤ Nat.card T ^ n := h.trans (Nat.pow_le_pow_right Nat.card_pos h')

theorem ClassicalFamily.aut_power (h : ClassicalFamily T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ (2+2*128) := by
  rcases h with hl|hs|hu|ho
  · exact raise_bound hl.aut_power (by decide : 25 ≤ 2+2*128)
  · exact raise_bound hs.aut_power (by decide : 4 ≤ 2+2*128)
  · rcases hu.root_or_paired with hr|hp
    · exact hr.aut_power
    exact raise_bound hp.aut_power (by decide : 68 ≤ 2+2*128)
  rcases ho.root_or_paired with hr|hp
  · exact hr.aut_power
  exact raise_bound hp.aut_power (by decide : 68 ≤ 2+2*128)

theorem ExplicitClassification.aut_power_of_order (main : ExplicitClassification.{0})
    (ha : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 123010 := by
  rcases main.sizeCase T with h|hc|hb
  · exact (ha h).elim
  · exact raise_bound hc.aut_power (by decide : 2+2*128 ≤ 123010)
  rw [show 123010 = 2+2*248^2 by decide]
  exact hb.aut_power

end GI.Simple

module

public import GITheory.Group.Height.Alternating

@[expose] public section

/-!
# Strict drops for separated degrees and products

A near-full support may have the same price as the parent. If the
support has type I or misses a prescribed fraction of the letters then
the three-unit gap holds, including across a rounded transition.
-/

namespace GI.Height.Alternating

open GI.Height.Dyadic

variable {a b s t : ℕ}

theorem saturated_near (ht : 5 ≤ t) (h : ¬ TypeI t) (hs : t ≤ 2*s) :
    massAt s = altCost s :=
  saturated (by have := large ht h; omega)

theorem gap_mass (ht : 5 ≤ t) (h : ¬ TypeI t) (hs : s < t) :
    raw s + 3 ≤ massAt t := by
  rw [saturated_near ht h (show t ≤ 2*t by omega)]
  have hu : raw s ≤ altCost s := (raw_le_mass s).trans (min_le_right _ _)
  unfold altCost at *
  omega

theorem gap (ht : 5 ≤ t) (h : ¬ TypeI t) (hs : 2 ≤ s) (hst : s < t)
    (hx : TypeI s ∨ 2^20*s+t ≤ 2^20*t) :
    raw s + 3 ≤ raw t := by
  apply le_min (gap_mass ht h hst)
  rcases hx with hi|hr
  · rw [raw_eq hi]
    exact hi.trans (Dyadic.mono hs hst.le coefficient_pos)
  have hc : 3*t + coefficient*s ≤ coefficient*t := by
    have hi := Nat.mul_le_mul_right (t - s) coefficient_ge
    rw [Nat.mul_sub, Nat.mul_sub] at hi
    omega
  exact (Nat.add_le_add_right (raw_le_budget s) _).trans (step hs hst.le coefficient_pos hc)

theorem price_gap (ht : 5 ≤ t) (h : ¬ TypeI t) (hs : 2 ≤ s) (hst : s < t)
    (hx : TypeI s ∨ 2^20*s+t ≤ 2^20*t) :
    price s + 3*multiplier ≤ price t := by
  rw [mul_comm 3,price,price,← mul_add]
  exact Nat.mul_le_mul_left _ (gap ht h hs hst hx)

theorem product (h : ¬ TypeI t) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a*b ≤ t) :
    budget coefficient a + budget coefficient b + 3 ≤ raw t := by
  have hp := (budget_mul coefficient ha hb).trans
    (Dyadic.mono (show 2 ≤ a*b by nlinarith) hab coefficient_pos)
  have hu := budget_le h
  have hc : 5 ≤ coefficient / 2 := by have := coefficient_ge; omega
  omega

theorem product_price (h : ¬ TypeI t) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a*b ≤ t) :
    (1+multiplier * budget coefficient a) + (1+multiplier * budget coefficient b) + 1 ≤
      price t := by
  have hx := product h ha hb hab
  unfold price multiplier
  omega

theorem upper (ht : 2 ≤ t) :
    price t ≤ multiplier * ((Nat.log 2 t + 1) * coefficient) := by
  apply Nat.mul_le_mul_left
  exact (raw_le_budget t).trans ((Nat.sub_le _ _).trans (Dyadic.upper ht coefficient_pos).le)

theorem lower_price (ht : 5 ≤ t) (h : ¬ TypeI t) :
    multiplier * Nat.log 2 t * coefficient ≤ price t + multiplier * (coefficient/2 + 2) := by
  have hu := budget_le h
  have hl := Dyadic.lower coefficient (show 2 ≤ t by omega)
  have he := budget_eq coefficient (show 2 ≤ t by omega)
  rw [mul_assoc,price,← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

end GI.Height.Alternating



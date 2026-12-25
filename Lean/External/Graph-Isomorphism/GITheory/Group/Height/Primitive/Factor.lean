module

public import GITheory.Group.Height.Primitive.Action
public import GITheory.Group.Height.Primitive.Natural
public import GITheory.Group.Simple.Alternating.Outer

@[expose] public section

/-!
# Pricing the simple factor of a transitive normal power
-/

namespace GI.Height.Primitive

open GI.Simple GI.CFSG

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {s t a : ℕ}

theorem factor_cost (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor) (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (hs : s ≤ t) (hd : EmbedsSym s T)
    (ha : 5 ≤ letters T → letters T ^ 4 ≤ 2^40 * s^3)
    (hb : a ≤ Nat.log 2 s) :
    ∃ e, OuterBudget.Fits T e ∧ multiplier * Nat.log 2 s +
      (price T + e + 256 * multiplier * a) + 3 ≤ Alternating.price t := by
  have hlength := Nat.le_mul_of_pos_left (Nat.log 2 s + 1) Scale.cube_pos
  by_cases ho : 5 ≤ letters T
  · obtain ⟨_,⟨f⟩⟩ := letters_mem ho
    obtain ⟨e,he,hu⟩ := OuterBudget.alternating_steps ho f
    refine ⟨e,he,?_⟩
    rw [price_alt ho f]
    have hw := with_alt ht h hs ho (ha ho)
      (b := multiplier * Nat.log 2 s + e + 256 * multiplier * a) (by unfold multiplier; omega)
    omega
  obtain ⟨e,hu,he⟩ := estimates T
  refine ⟨e,he,margin ht h hs ?_⟩
  have hn := main.small_volume hd ho
  have hp := (price_le_cap T).trans (Nat.mul_le_mul_left _ (cap_bound hn))
  have hh := e_bound hn hu
  unfold multiplier at hp ⊢
  omega

end GI.Height.Primitive


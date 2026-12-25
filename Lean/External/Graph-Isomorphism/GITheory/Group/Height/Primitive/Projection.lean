module

public import GITheory.Group.Height.Primitive.All

@[expose] public section

/-!
# Large transitive projections

An orbit projection that survives at the full parent price must
contain the alternating group on almost all the letters.
-/

namespace GI.Height

open GI.RightAction Simple Equiv

variable (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)

include main estimates

theorem permutation_log {X : Type} [Finite X] (D : Subgroup (Perm X)) :
    height D ≤ 2^564 * CFSG.Scale.cube * (Nat.log 2 (Nat.card X) + 1) := by
  by_cases h : 2 ≤ Nat.card X
  · have hu := permutation_budget main estimates D
    have hs := Dyadic.upper h Alternating.coefficient_pos
    unfold Alternating.cost Dyadic.budget multiplier Alternating.coefficient at hu
    unfold Alternating.coefficient at hs
    rw [mul_left_comm (Nat.log 2 (Nat.card X) + 1), mul_comm (Nat.log 2 (Nat.card X)+1)] at hs
    rw [mul_assoc]
    have := Nat.mul_pos CFSG.Scale.cube_pos (Nat.succ_pos (Nat.log 2 (Nat.card X)))
    omega
  exact (height.mass_bound D).trans
    (by rw [mass.small_degree D (by omega),Nat.mul_zero]; exact Nat.zero_le _)

theorem large_projection {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}
    (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (D : Subgroup (Perm X)) (hp : (ofPerm D.subtype).Transitive)
    (hs : Nat.card X ≤ t) (hl : Alternating.price t ≤ height D) :
    5 ≤ Nat.card X ∧ 2^20*t < 2^20*Nat.card X + t ∧ alternatingGroup X ≤ D := by
  have he := Alternating.large ht h
  have hn : 2 ≤ Nat.card X := by
    by_contra! hsmall
    have hb := height.mass_bound D
    rw [mass.small_degree D (by omega),Nat.mul_zero] at hb
    have hm := Alternating.positive ht
    unfold Alternating.price multiplier at hl
    omega
  have ha : alternatingGroup X ≤ D := by
    by_contra hh
    have hi := transitive_step main estimates ht h D hp hh hs
      (fun K _ _ => permutation_budget main estimates K)
    omega
  have hw := permutation_budget main estimates D
  have hg : 2^20*t < 2^20*Nat.card X + t := by
    by_contra! hc
    have hx := Dyadic.step hn hs Alternating.coefficient_pos
      (show 5*t + Alternating.coefficient*Nat.card X ≤ Alternating.coefficient*t by
        have hi := Nat.mul_le_mul_right (t - Nat.card X) Alternating.coefficient_ge
        rw [Nat.mul_sub, Nat.mul_sub] at hi
        omega)
    have hy := Alternating.budget_le h
    unfold Alternating.cost multiplier at hw
    unfold Alternating.price multiplier at hl
    omega
  exact ⟨by omega,hg,ha⟩

end GI.Height

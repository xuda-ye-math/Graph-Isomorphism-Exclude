module

public import GITheory.Group.Height.Primitive.Budget

@[expose] public section

/-!
# Every permutation subgroup fits its dyadic budget

Only images on individual orbits enter the proof. The recursion
decreases the degree strictly at the block decomposition.
-/

namespace GI.Height

open GI.RightAction Simple Equiv

variable (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)

include main estimates

theorem transitive_step {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}
    (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (D : Subgroup (Perm X)) (hp : (ofPerm D.subtype).Transitive)
    (hn : ¬ alternatingGroup X ≤ D) (hs : Nat.card X ≤ t)
    (ih : ∀ {Y : Type} [Finite Y] (K : Subgroup (Perm Y)), Nat.card Y < Nat.card X →
      2 ≤ Nat.card Y → height K ≤ Alternating.cost (Nat.card Y)) :
    height D + 1 ≤ Alternating.price t := by
  rcases subsingleton_or_nontrivial D with _|_
  · have he := height.le_iff.mpr ((At.zero D).mpr inferInstance)
    have hl := Alternating.positive ht
    unfold Alternating.price multiplier
    omega
  have hf : Function.Injective (ofPerm D.subtype).toPerm := by
    rw [toPerm_ofPerm]
    exact D.subtype_injective
  rcases (ofPerm D.subtype).primitive_or_partition (MonoidHom.id D) Function.surjective_id
      (by rw [MonoidHom.ker_eq_bot _ hf];exact bot_le) with hm|⟨r,hr,hb,hu⟩
  · exact (Nat.add_le_add_left (by decide : 1 ≤ 3) _).trans
      (primitive_alt_of_estimates main estimates ht h D hm hn hs)
  exact Alternating.block_price hp hf hr hb hu h hs ih

theorem permutation_step {X : Type} [Finite X] (D : Subgroup (Perm X))
    (ih : ∀ {Y : Type} [Finite Y] (K : Subgroup (Perm Y)), Nat.card Y < Nat.card X →
      2 ≤ Nat.card Y → height K ≤ Alternating.cost (Nat.card Y)) : height D ≤ Alternating.cost (Nat.card X) := by
  classical
  let ρ := ofPerm D.subtype
  have hf : Function.Injective ρ.toPerm := by rw [toPerm_ofPerm]; exact D.subtype_injective
  apply height.le_iff.mpr
  apply Orbit.all ρ hf
  intro x
  let Y := Orbit.points ρ x
  let K := (Orbit.project ρ x).range
  change At _ K
  have hu : Nat.card Y ≤ Nat.card X := Orbit.bound ρ x
  by_cases hy : 2 ≤ Nat.card Y
  · apply height.le_iff.mp
    apply le_trans _ (Alternating.cost_mono hy hu)
    by_cases hx : Nat.card Y < 5
    · have ha := (height.mass_bound K).trans (Nat.mul_le_mul_left _ (mass.permutation (X := Y) K))
      have hb := Alternating.cost_large hy
      unfold multiplier at *
      omega
    by_cases ht : Alternating.TypeI (Nat.card Y)
    · apply (height.mass_bound K).trans
      exact (Nat.mul_le_mul_left _ ((mass.permutation (X := Y) K).trans
        (Alternating.cost_typeI ht hy))).trans (Nat.le_add_left _ 1)
    have : Fintype Y := Fintype.ofFinite _
    by_cases hn : alternatingGroup Y ≤ K
    · exact (Alternating.sign (X := Y) K (by omega) hn).trans (Alternating.price_cost _)
    apply le_trans _ (Alternating.price_cost _)
    have hw := transitive_step main estimates (le_of_not_gt hx) ht K
      (Orbit.transitive ρ x) hn (le_refl _)
    suffices h : height K + 1 ≤ Alternating.price (Nat.card Y) by omega
    apply hw
    intro Z _ L hl hz
    exact ih L (lt_of_lt_of_le hl hu) hz
  apply height.le_iff.mp
  exact (height.mass_bound K).trans
    (by rw [mass.small_degree K (show Nat.card Y ≤ 1 by omega),Nat.mul_zero]; exact Nat.zero_le _)

theorem permutation_budget {X : Type} [Finite X] (D : Subgroup (Perm X))
    : height D ≤ Alternating.cost (Nat.card X) := by
  apply permutation_step main estimates D
  intro Y _ K h _
  exact permutation_budget K
termination_by Nat.card X
decreasing_by exact h

end GI.Height





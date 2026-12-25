module

public import GITheory.Group.Height.Proper.Coefficient
public import GITheory.Group.Height.Proper.Power

@[expose] public section

/-!
# First-stage proper projection with no automorphism-order hypothesis

The explicit classification supplies the mass bound. The separate
outer estimate is only used to exclude a proper image at the very
top height in the nonalternating type II case.
-/

namespace GI.Height.Proper

open Simple

theorem classified_outer (main : CFSG.Factors) (T : Type)
    [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] :
    mass (Outer T) ≤ 20282 * mass T :=
  outer_coefficient (k := 20281) (by
    intro ha
    rw [show 20281+1 = 20282 by decide]
    exact main.aut_power ha)

namespace Row

variable {T I P H : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Finite I] [Group P] [Finite P] {A F : Subgroup P} [F.Normal] {p : I → F →* T}
    (r : Row p) {j : ℕ}

include r

theorem classified_size (main : CFSG.Factors)
    (hc : Subgroup.centralizer (F : Set P) = ⊥) : mass P ≤ 20480 * mass F :=
  (r.mass_scaled hc (classified_outer main T)).trans
    (Nat.mul_le_mul_right _ (by decide : 129+20282 ≤ 20480))

variable [Group H] [Finite H]

theorem first_of_estimates (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (h : A ⊔ F = ⊤) (ha : A ≠ ⊤) (hnt : Nontrivial A)
    (hc : Subgroup.centralizer (F : Set P) = ⊥) (hfirst : TypeI T ∨ ¬ 5 ≤ letters T)
    (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i))
    (hj : j+1 ≤ height H) (hs : IsSection H P) :
    potential A ≤ potential H - 1 / 2^15 :=
  r.proper_budget h ha hnt (cheap_first_of_estimates main estimates hfirst) hu ht
    (r.classified_size main hc) hj (mass.of_section hs)

theorem first (main : CFSG.Factors) (outer : OuterSolvable.{0})
    (h : A ⊔ F = ⊤) (ha : A ≠ ⊤) (hnt : Nontrivial A)
    (hc : Subgroup.centralizer (F : Set P) = ⊥) (hfirst : TypeI T ∨ ¬ 5 ≤ letters T)
    (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i))
    (hj : j+1 ≤ height H) (hs : IsSection H P) :
    potential A ≤ potential H - 1 / 2^15 :=
  r.first_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor h ha hnt hc hfirst
    hu ht hj hs

end Row
end GI.Height.Proper

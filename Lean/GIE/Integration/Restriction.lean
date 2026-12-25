module

public import GIE.Restriction.Full
public import GIE.Restriction.Orders
public import GIE.Restriction.Family

@[expose] public section

/-! # Proposition 4.4 for ordinary and pair-coloured closures

The scene carries a vertex word and an ordered-pair word. Both closures
are returned as masks. The group acts on the first closure, with slots
numbered in increasing order. The representative maps the second to
the first. Unequal orders are rejected before reading the seed action. -/

noncomputable section
namespace GIE

open GI GI.RAM GI.LogSquared.Feedback GI.FiniteAlgebra.Transport GIE.Lift

def Restriction.input (u : Expansion) := Restriction.packet u.n u.n u.input

def RestrictionBound (p : RAM.Program) (a b : ℕ) : Prop :=
  (∀ u : Expansion, ∃ z : Candidate.Result u.size,
    u.Contract z ∧ u.ExactOnFull z ∧ RAM.RunsIn p (Restriction.input u) (u.reply z)
      (LogSquaredBudget a b (Restriction.input u).length u.t)) ∧
  (∀ r s, r ≠ s → ∀ body : Bits,
    IsEmpty (Fin r ≃ Fin s) ∧
    RAM.RunsIn p (Restriction.packet r s body) [false]
      (LogSquaredBudget a b (Restriction.packet r s body).length 0))

theorem restriction_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), RestrictionBound p a b := by
  obtain ⟨S,h⟩ := subsets_service classification
  obtain ⟨p,a,b,w,d⟩ := Restriction.Job.guarded Expansion.n (Expansion.project_service h)
  exact ⟨p,a,b,fun u => ⟨_,u.meets S,u.exact_on_full S,w u⟩,d⟩

end GIE

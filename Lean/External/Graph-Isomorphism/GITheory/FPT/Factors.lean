module

public import GITheory.FPT.Classification
public import GITheory.Group.Height.Outer.Local

@[expose] public section

/-!
# Two ways to account for exceptional simple factors

One may identify a group with a named local model. Alternatively one can
work in the original representation: an additive root with square scalars
and the order estimate give short generators, while the local outer
estimate controls all subgroup actions. The second method saves a change
of representation when the classification theorem already supplies a
root subgroup and a proof of solvability of the outer group.

These are intermediate facts about the proof. The graph algorithm
receives neither a group representation nor a certificate as input.
-/

namespace GI.CFSG

open Simple

/-- The second alternative keeps the root and the outer estimate for
the same simple factor. The power counts matrix entries in dimension
at most 52 for the Ree and Tits groups. -/
def ExceptionalFactor (T : Type) [Group T] [Finite T] : Prop :=
  ExceptionalModel T ∨ (BoundedRoot.{0,0} T (52 ^ 2) ∧ Height.OuterBudget.Low T)

theorem ExceptionalFactor.bounded {T : Type} [Group T] [Finite T] (h : ExceptionalFactor T) :
    BoundedRoot.{0,0} T (248 ^ 2) := by
  rcases h with hm | ⟨hr, -⟩
  · exact hm.bounded
  exact hr.mono (by decide)

/-- Internal alternatives used for each perfect simple factor. -/
def Factors : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    (NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalFactor T) ∨ Sporadic T

/-- A classification in the local models supplies the factor estimates
without an additional hypothesis. -/
theorem factors (h : CFSG) : Factors := by
  intro T _ _ _ _
  exact (h.alternatives T).imp_left (Or.imp_right (Or.imp_right Or.inl))

end GI.CFSG

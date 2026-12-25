module

public import GIE.Restriction.Compact

@[expose] public section

/-! # Proposition 4.4 directly from the two seed-slot tables -/

noncomputable section
namespace GIE

open GI GI.LogSquared.Feedback GIE.Restriction

def Restriction.SeedQuery.word (q : SeedQuery) := packet q.n q.n q.input

/-- The only maps on the input tape act on the seed slots. The computed
answer refers to the closure slots in the same order. The same program
rejects unequal graph orders without inspecting the body. -/
def CompactBound (p : RAM.Program) (a b : ℕ) : Prop :=
  (∀ q : SeedQuery, ∃ r : Candidate.Result q.task.size,
    q.family.Answer r ∧ RAM.RunsIn p q.word (q.task.reply r)
      (LogSquaredBudget a b q.word.length q.t)) ∧
  (∀ i j, i ≠ j → ∀ w, IsEmpty (Fin i ≃ Fin j) ∧
    RAM.RunsIn p (packet i j w) [false] (LogSquaredBudget a b (packet i j w).length 0))

theorem compact_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), CompactBound p a b := by
  obtain ⟨S,h⟩ := subsets_service classification
  obtain ⟨p,a,b,w,d⟩ := Job.guarded SeedQuery.n (SeedQuery.run h)
  exact ⟨p,a,b,fun q => ⟨_,q.family.interpret q.completion q.bound (q.task.projected S)
    (q.task.meets S) (q.task.exact_on_full S),w q⟩,d⟩

end GIE

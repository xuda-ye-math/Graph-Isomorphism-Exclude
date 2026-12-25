module

public import GIE.Integration.Subsets
public import GIE.Lift.Run

@[expose] public section

/-! # The moving closure interface used by marked pieces -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Machine

open GIE.Lift GIE.Records

theorem expansion_service {S : CoprimeSolver} (h : SubsetProgram 20 S) :
    Routine 17 Expansion.t Expansion.input (fun u => Candidate.word (u.output S)) :=
  Expansion.routine (Stage.routine (Batch.routine (Rows.Coset.routine (Rows.routine h))))

/-- The output represents all required restrictions. It need not be exact away from the core. -/
def ClosureBound (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ u : Expansion, ∃ r : Candidate.Pool u.n u.t,
    Candidate.short r ∧
    (∀ f : Maps u.n, u.A.Matches u.B f →
      (∃ w ∈ Candidate.members u.seed, ∀ i, u.B.seed i → w i = f i) →
      ∃ w ∈ Candidate.members r, ∀ i, Closure.cl u.B.color u.B.arc u.t u.B.seed i → w i = f i) ∧
    RAM.RunsIn p u.input (Candidate.word r) (LogSquaredBudget a b u.input.length u.t)

theorem closure_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), ClosureBound p a b := by
  obtain ⟨S,h⟩ := subsets_service classification
  obtain ⟨p,a,b,run⟩ := standalone (N := fun u : Expansion => u.input.length)
    (d := Expansion.t) (x := Expansion.input) (k := 17) (y := fun u => Candidate.word (u.output S))
    (expansion_service h) (fun _ => le_rfl)
  exact ⟨p,a,b,fun u => ⟨u.output S,u.short S,fun _ h e => Expansion.complete S h e,run u⟩⟩

end GIE

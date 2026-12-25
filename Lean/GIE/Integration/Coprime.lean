module

public import GIE.Integration.Services
public import GIE.Vectors.Program
public import Isomorphism.LogSquared.Feedback.Standalone

@[expose] public section

/-! # Uniform bit complexity of vector transport in coprime characteristic -/

namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Vectors GIE.Machine

def CoprimeBound (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ q : Query, ∃ r : Option (GeneratorCoset q.N.G),
    answers r = {g | q.N.action.act g q.source = q.target} ∧
    (∀ z, r = some z → z.generators.length ≤ q.s*q.s) ∧
    RAM.RunsIn p q.input (Solvable.reply q.act r)
      (LogSquaredBudget a b q.input.length q.d)

theorem coprime_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), CoprimeBound p a b := by
  obtain ⟨⟨S⟩,⟨L⟩⟩ := backends classification
  have h := Query.routine classification L S (k := 22) le_rfl
  obtain ⟨p,a,b,run⟩ := standalone (N := fun q : Query => q.input.length)
    (d := Query.d) (x := Query.input) (k := 22)
    (y := fun q => Solvable.reply q.act (q.solve classification L S).answer)
    h (fun _ => le_rfl)
  refine ⟨p,a,b,fun q => ?_⟩
  let y := q.solve classification L S
  exact ⟨y.answer,y.exact,y.short,run q⟩

end GIE

module

public import GIE.Integration.Coprime
public import GIE.Subsets.Program

@[expose] public section

/-! # Uniform bit complexity of complete subset transport -/

namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Vectors GIE.Subsets GIE.Machine

def SubsetProgram (k : ℕ) (S : CoprimeSolver) : Prop :=
  Routine k Request.t Request.input (fun q => q.reply S)

theorem subsets_service (classification : GI.CFSG) : ∃ S, SubsetProgram 20 S := by
  obtain ⟨⟨T⟩,⟨L⟩⟩ := backends classification
  let P : VectorFunction := fun q => q.solve classification L T
  exact ⟨service P,Subsets.routine (P := P) (k := 20) (Query.routine classification L T le_rfl)⟩

def SubsetBound (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ q : Request, ∃ r : Option (GeneratorCoset q.G),
    answers r = {g | Transport.move q.A.family (q.ρ g) = q.B.family} ∧
    (∀ z, r = some z → z.generators.length ≤ q.v*q.v) ∧
    RAM.RunsIn p q.input (Solvable.reply q.D.embedding r)
      (LogSquaredBudget a b q.input.length q.t)

theorem subsets_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), SubsetBound p a b := by
  obtain ⟨S,h⟩ := subsets_service classification
  obtain ⟨p,a,b,run⟩ := standalone (N := fun q : Request => q.input.length)
    (d := Request.t) (x := Request.input) (k := 20) (y := fun q => q.reply S)
    h (fun _ => le_rfl)
  exact ⟨p,a,b,fun q => ⟨(q.solve S).answer,(q.solve S).exact,(q.solve S).short,run q⟩⟩

end GIE

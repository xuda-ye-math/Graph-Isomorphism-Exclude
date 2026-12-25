module

public import GIE.Integration.Subsets
public import GIE.Tuples.Translate

@[expose] public section

/-! # Generators for the complete coset in the original faithful action -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Machine

def RecordBound {ι : Type*} (v d : ι → ℕ) (x : ι → Bits)
    (solutions : ∀ i, Set (Equiv.Perm (Fin (v i)))) (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ i, ∃ z : Option (GeneratorCoset (Equiv.Perm (Fin (v i)))),
    answers z = solutions i ∧
    (∀ r, z = some r → r.generators.length ≤ v i * v i) ∧
    RAM.RunsIn p (x i) (Solvable.reply (MonoidHom.id _) z)
      (LogSquaredBudget a b (x i).length (d i))

theorem records_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), RecordBound
      (fun q : Records.Rows.Coset => q.q.v) (fun q => q.q.t)
      Records.Rows.Coset.input Records.Rows.Coset.solutions p a b := by
  obtain ⟨S,h⟩ := subsets_service classification
  have r := Records.Rows.Coset.routine (S := S) (k := 19) (Records.Rows.routine h)
  obtain ⟨p,a,b,run⟩ := standalone (N := fun q : Records.Rows.Coset => q.input.length)
    (d := fun q => q.q.t) (x := Records.Rows.Coset.input) (k := 19) (y := fun q => q.output S)
    r (fun _ => le_rfl)
  exact ⟨p,a,b,fun q => ⟨(q.solve S).answer,(q.solve S).exact,(q.solve S).short,run q⟩⟩

theorem tuples_of_cfsg (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), RecordBound
      (fun q : Tuples.Request.Coset => q.q.v) (fun q => q.q.t)
      Tuples.Request.Coset.input Tuples.Request.Coset.solutions p a b := by
  obtain ⟨S,h⟩ := subsets_service classification
  have r := Tuples.Request.Coset.routine (S := S) (d := 18)
    (Tuples.Request.routine (S := S) (d := 19) h)
  obtain ⟨p,a,b,run⟩ := standalone (N := fun q : Tuples.Request.Coset => q.input.length)
    (d := fun q => q.q.t) (x := Tuples.Request.Coset.input) (k := 18) (y := fun q => q.output S)
    r (fun _ => le_rfl)
  exact ⟨p,a,b,fun q => ⟨(q.solve S).answer,(q.solve S).exact,(q.solve S).short,run q⟩⟩

end GIE

module

public import Isomorphism.LogSquared.FrameRAM.FactorLift

@[expose] public section

/-! # The radical and nonunit algorithms on the same explicit prime algebra input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting

namespace Certificates
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Nonunit.Visible Γ b)
include h

theorem radical :
    ∃ r : ∀ i, List (A i), Word Γ (fun i => matrix (b i) (r i)) ∧
      ∀ i, (r i).length ≤ n i ∧ LinearIndependent (ZMod (p i)) (r i).get ∧
        rowSpan (ZMod (p i)) (r i) = (Ring.jacobson (A i)).restrictScalars (ZMod (p i)) :=
  ⟨fun i => Radical.radicalBasis (Basis.singleton (Fin 1) (ZMod (p i))) (b i),
    GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM.radical_basis h,
    fun i => Radical.radicalBasis_correct _ (b i)⟩

variable [∀ i, Nontrivial (A i)]

theorem singular :
    ∃ r : ∀ i, Option (A i), Word Γ (fun i => Elimination.result (axes (b i)).tests (r i)) ∧
      ∀ i, match r i with
      | none => IsField (A i)
      | some x => x ≠ 0 ∧ ¬IsUnit x := by
  refine ⟨fun i => Nonunit.out (GI.FiniteAlgebra.Nonunit.run (b i)),h.run Nonunit.twisted,?_⟩
  intro i
  dsimp only
  cases GI.FiniteAlgebra.Nonunit.run (b i) with
  | field h => exact h
  | found x hx hu => exact ⟨hx,hu⟩

end Certificates
end Splitting

end GI.LogSquared.FrameRAM
end

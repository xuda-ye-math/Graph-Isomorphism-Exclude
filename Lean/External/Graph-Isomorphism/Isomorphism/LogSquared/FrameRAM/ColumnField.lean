module

public import Isomorphism.LogSquared.FrameRAM.ColumnGrades

@[expose] public section

/-! # Index the same field basis in a grade and in the computed semisimple quotient -/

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

namespace Reduction
variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    [Finite A] (b : Basis (Fin n) (ZMod p) A)

attribute [local instance] finiteResidue
variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {σ : G → A ≃+* A}
    (H : Law σ N) {j k : Index (reducedBasis b)} {g : G}


abbrev degreeOf {V : Type} [AddCommGroup V] [Module (ZMod p) V] {r : ℕ}
    (_ : Basis (Fin r) (ZMod p) V) := r

abbrev length (j : Index (reducedBasis b)) := degreeOf (p := p) ((plan b).fieldBasis j)

abbrev scalars (j : Index (reducedBasis b)) :
    Basis (Fin (length b j)) (ZMod p) ((presentation b H).D.K (slot b H j)) := by
  dsimp +instances only [presentation,slot,FieldAction.install]
  exact (plan b).fieldBasis j

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end

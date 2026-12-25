module

public import Isomorphism.LogSquared.FrameRAM.AdjustSelect

@[expose] public section

/-! # Name the same slot before and after installing the factor presentation -/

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


abbrev slot (j : Index (reducedBasis b)) : Fin (presentation b H).n := by
  dsimp only [presentation,FieldAction.install]
  exact j

abbrev pivot (j : Index (reducedBasis b)) : Fin ((plan b).degree j) :=
  ⟨0,Nat.pos_of_ne_zero (positive b j).out⟩

def diagonal (j : Index (reducedBasis b)) :=
  single b j (pivot b j) (pivot b j) 1

theorem diagonal_eq (j : Index (reducedBasis b)) :
    (presentation b H).coefficient (slot b H j) (diagonal b j) = Matrix.single 0 0 1 := by
  dsimp +instances only [Presentation.coefficient,presentation,FieldAction.install,slot]
  change (project (plan b).grid (diagonal b j) j).transpose =
    Matrix.single (pivot b j) (pivot b j) 1
  rw [diagonal,single_eq,Blocks.Motion.cell,Pi.single_eq_same,Matrix.transpose_single]

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end

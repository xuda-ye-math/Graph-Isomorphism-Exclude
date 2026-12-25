module

public import Isomorphism.LogSquared.FrameRAM.FactorScalar

@[expose] public section

/-! # Read the permutation and the center map in the same quotient chart -/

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

def motion : FieldAction (plan b).K (G ⧸ N) := by
  have := positive b
  exact through (plan b).K (plan b).degree (H.reduced (plan b).grid)

variable (hit : (motion b H).Hits j k (QuotientGroup.mk' N g))

theorem lifted (z : A ⧸ Ring.jacobson A) :
    project (plan b).grid (lift b z) = (plan b).grid z :=
  congrArg (plan b).grid (lift_eq b z)

include hit

theorem tag_sent :
    quotient (p := p) (A := A) (σ g (lift b (tag (reducedBasis b) j))) =
      tag (reducedBasis b) k := by
  have := positive b
  apply (plan b).grid.injective
  change Blocks.Motion.project (plan b).grid (σ g (lift b (tag (reducedBasis b) j))) = _
  rw [← reduced_apply,lifted,Layout.grid_tag,Layout.grid_tag]
  exact mask_sent (H.reduced (plan b).grid) hit

theorem diagonal_sent (c : (plan b).K j) :
    project (plan b).grid (σ g (lift b ((plan b).diagonal j c))) =
      Pi.single k (Matrix.scalar _ (hit.arrow c)) := by
  have := positive b
  rw [← reduced_apply,lifted,Layout.grid_diagonal]
  exact scalar_sent (H.reduced (plan b).grid) hit c

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end

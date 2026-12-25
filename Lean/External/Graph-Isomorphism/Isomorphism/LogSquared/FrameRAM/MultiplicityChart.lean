module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityInstall

@[expose] public section

/-! # Identify the installed coordinate function with the displayed arrays -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M)

open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue
variable [Finite A]

variable {N : Subgroup G} [N.Normal] (H : Motion.Law M.action.twist N)

abbrev chart : Motion.ArrayChart (Motion.bandAction M) (presentation d.algebra H) :=
  Multiplicity.realizeOn M (presentation d.algebra H) d.basis

theorem reads (x : Motion.band M) :
    letI := d.over
    haveI := positive d.algebra
    HEq ((d.chart H).coord x)
      (Multiplicity.arrays (plan d.algebra).K (plan d.algebra).degree (Motion.band M) d.basis x) := by
  dsimp +instances only [chart,Multiplicity.realizeOn,presentation,Motion.FieldAction.install,«over»,grid]
  exact HEq.rfl

end Data
end Bands

end GI.LogSquared.FrameRAM
end

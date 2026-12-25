module

public import Isomorphism.LogSquared.FrameRAM.StackHost

@[expose] public section

/-! # The recursive comparison over the installed field and its entire locking subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M) {N : Subgroup G} [N.Normal]
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue
variable [Finite A] (H : Motion.Law M.action.twist N) (j : Index (reducedBasis d.algebra))

abbrev stage := presentation d.algebra H
abbrev position := slot d.algebra H j
abbrev locked := (d.stage H).localGroup (d.position H j)
abbrev rankMatch (g : G) :=
  (d.chart H).rank (d.position H j) (destination M g) =
    (d.profile (d.stage H)).left (d.position H j)

def stacked (u : Stacks.Host G) (g : G) (he : d.rankMatch H j g) (s : Seeds (d.locked H j)) :=
  d.call (d.stage H) (d.position H j) g he (Reduction.scalars d.algebra H j)
    (u.atGroup (d.locked H j) s)

theorem degree (u : Stacks.Host G) (g : G) (he : d.rankMatch H j g) (s : Seeds (d.locked H j)) :
    (d.stacked H j u g he s).node.v.d = (d.profile (d.stage H)).child (d.position H j) :=
  d.call_dimension _ _ _ _ _ _

end Data
end Bands

end GI.LogSquared.FrameRAM
end

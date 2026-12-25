module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousData
public import Isomorphism.LogSquared.FrameRAM.StackHost
public import Isomorphism.LogSquared.FrameRAM.TransversalBasis

@[expose] public section

/-! # The sole possible difference child of a successful slice -/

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


variable (c : GeneratorCoset G) (hc : matched M c)


variable [Finite G] (u : Stacks.Host G)

def tailSeeds : Seeds (Tail.group c) :=
  ⟨Tail.gens c groupMember_spec,Tail.top c groupMember_spec,Tail.length c groupMember_spec⟩

def affineJob : Homogeneous.Call where
  p := p
  W := Delta M
  n := d.packed.1
  b := d.deltaBasis
  G := Tail.group c
  u := u.atGroup (Tail.group c) (tailSeeds c)
  move := (lifts c hc).homogeneous start
  goal := shift c hc

theorem affine_size :
    (d.affineJob c hc u).node.v.d = Sections.height (ZMod p) (factor M) + 1 :=
  (d.affineJob c hc u).dimension.trans (congrArg (·+1) d.height)

end Data
end Bands

end GI.LogSquared.FrameRAM
end

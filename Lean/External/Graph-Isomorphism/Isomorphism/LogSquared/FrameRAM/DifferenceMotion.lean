module

public import Isomorphism.LogSquared.FrameRAM.DifferenceEndpoint

@[expose] public section

/-! # Evaluate the linear and translation terms at the same preimage -/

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


variable (g : Tail.group c)

theorem pre_low :
    (lifts c hc).low g (d.pre g.val • originPoint) = originPoint :=
  d.pre_eq g.val

theorem image_eq (f : Delta M) :
    entry ((lifts c hc).linear.act g f) =
      (lifts c hc).high g (d.pre g.val • entry f) := by
  have e := (lifts c hc).image_low g f (d.pre g.val • originPoint)
  rw [d.pre_low c hc g,map_smul] at e
  exact e

theorem delta_eq :
    entry ((lifts c hc).delta start g) =
      (lifts c hc).high g (d.pre g.val • (contact M).mkQ M.point) -
        (contact M).mkQ M.point := by
  have e := (lifts c hc).move_low g start.lift (d.pre g.val • originPoint)
  rw [d.pre_low c hc g,map_smul,start_on] at e
  change (lifts c hc).move g start.lift originPoint - start.lift originPoint = _
  rw [e,start_on]

theorem high_eq (y : High M) :
    (lifts c hc).high g y =
      (contact M).mkQ (M.action.act g.val (d.raiseHigh y)) := by
  change (M.action.restrict (Tail.group c)).down (M.action.source_fixed c hc) g y = _
  erw [← (M.action.restrict (Tail.group c)).down_mk (M.action.source_fixed c hc) g]
  exact congrArg ((lifts c hc).high g)
    (GI.Auxiliary.Radical.Space.right d.base d.contactRows d.contact_span y).symm

end Data
end Bands

end GI.LogSquared.FrameRAM
end

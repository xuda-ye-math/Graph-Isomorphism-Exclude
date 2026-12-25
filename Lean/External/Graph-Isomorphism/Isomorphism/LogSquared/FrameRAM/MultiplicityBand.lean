module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityWrite
public import Isomorphism.LogSquared.FrameRAM.BandOutput
public import Isomorphism.LogSquared.FrameRAM.FactorLift

@[expose] public section

/-! # Descend the band action to the computed product ring -/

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

abbrev grid := (plan d.algebra).grid

theorem kernel :
    RingHom.ker (Motion.project d.grid) ≤ RingHom.ker (Module.toAddMonoidEnd A (Motion.band M)) := by
  have e : RingHom.ker (Motion.project d.grid) = Ring.jacobson A :=
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mk _) (f := d.grid.toRingHom)
      d.grid.injective).trans Ideal.mk_ker
  rw [e]
  intro a h
  rw [RingHom.mem_ker]
  exact AddMonoidHom.ext (Motion.annihilates M a h)

abbrev «over» := Cut.over (Motion.project d.grid) (Motion.project_surjective d.grid)
  (Motion.band M) d.kernel

theorem cell (i : Index (reducedBasis d.algebra)) (r s : Fin ((plan d.algebra).degree i))
    (a : (plan d.algebra).K i) (v : Motion.band M) :
    letI := d.over
    Motion.cell (plan d.algebra).K (plan d.algebra).degree i r s a • v =
      Reduction.single d.algebra i r s a • v := by
  let _ := d.over
  rw [← Reduction.single_eq d.algebra]
  exact Cut.over_smul _ _ _ d.kernel _ _

end Data
end Bands

end GI.LogSquared.FrameRAM
end

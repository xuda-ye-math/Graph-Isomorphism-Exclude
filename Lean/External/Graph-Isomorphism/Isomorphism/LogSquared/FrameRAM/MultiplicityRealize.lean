module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityInput

@[expose] public section

/-! # Realize the ticket chart using its computed band basis in place of arbitrary bases -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

open Blocks Blocks.Motion Blocks.Sections
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal] [Algebra (ZMod p) A] (M : Layer A (ZMod p) G)
    (P : Presentation p M.action.twist N)

theorem kernel :
    RingHom.ker (Motion.project P.chart) ≤
      RingHom.ker (Module.toAddMonoidEnd A (Motion.band M)) := by
  have e : RingHom.ker (Motion.project P.chart) = Ring.jacobson A :=
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mk _) (f := P.chart.toRingHom)
      P.chart.injective).trans Ideal.mk_ker
  rw [e]
  intro a h
  rw [RingHom.mem_ker]
  exact AddMonoidHom.ext (Motion.annihilates M a h)

def realizeOn {n : ℕ} (b : Basis (Fin n) (ZMod p) (Motion.band M)) :
    ArrayChart (bandAction M) P := by
  let q := Motion.project P.chart
  letI := Cut.over q (project_surjective P.chart) (Motion.band M) (kernel M P)
  let a := arrays P.D.K P.d (Motion.band M) b
  refine ⟨Motion.count P.D.K P.d (Motion.band M),
    LinearEquiv.ofBijective (a.toZModLinearMap p) (bijective P.D.K P.d (Motion.band M) b),?_⟩
  intro x z i
  change a (x • z) i = a z i * (q x i).transpose
  rw [← Cut.over_smul q (project_surjective P.chart) (Motion.band M) (kernel M P)]
  exact arrays_smul P.D.K P.d (Motion.band M) i b (q x) z

end Multiplicity

end GI.LogSquared.FrameRAM
end

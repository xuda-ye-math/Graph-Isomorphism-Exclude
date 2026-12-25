module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPanel
public import GIReduce.LogSquared.Positions.TreePassiveRoundAggregate

@[expose] public section

/-! # Charge the next integer cutoff at the original width and radius -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.LogSquared.Positions
namespace Scene
variable (d : Scene)
theorem width : d.panel.widthSum ≤ widthRate * d.src.v.P.widthSum :=
  width_total d.src.v d.a.s.q (MatrixImage.onto d.src) d.a.s.P d.a.index d.a.index_inj
    d.a.pairs d.kernel d.a.main d.a.completeGap d.small

theorem scan (H : Window d.src.z (d.t^14)) :
    d.limits.M + 4*d.src.z.t*d.limits.a ≤ scanRate 1 * (d.src.v.P.widthSum + d.src.z.r^2) :=
  (paired_parameters d.src.v d.a.s.q (MatrixImage.onto d.src) d.a.s.P d.a.index d.a.index_inj
    d.a.pairs d.kernel d.a.main d.a.completeGap d.small H).1

theorem digits (H : Window d.src.z (d.t^14)) :
    scanBits d.limits ≤ changedRate * (d.src.v.P.widthSum + d.src.z.r^2) := by
  apply (scan_cost (H.next 1 d.a.mass)).trans
  rw [changedRate,add_mul,mul_assoc 2 (scanRate 1),mul_assoc letterRate]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (d.scan H)) (Nat.mul_le_mul_left _ ?_)
  apply (Nat.pow_le_pow_left (radius_bounds H.positive).2 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
end Scene
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end

module

public import Isomorphism.LogSquared.FrameRAM.TransversalRows
public import Isomorphism.LogSquared.FrameRAM.GradePlan

@[expose] public section

/-! # The specific coset list used by a live ticket -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions Blocks.Sections
open scoped _root_.Classical
namespace Sheet
attribute [local instance] residue_normal finiteImage

variable {b : Sheet} {x : b.Mark} (u : Numbering x) (c : GeneratorCoset (image x))

abbrev Numbering.representatives :=
  tails ((residue x).subgroupOf (Tail.group c)) (memberAt u.domain (residualGens x) _)
    (memberAt_iff (residue x) u.domain (residualGens x) (residual_eq x) _)
    (Tail.gens c u.domain.member_iff) b.costCap

theorem Numbering.transversalBound :
    ((residue x).subgroupOf (Tail.group c)).index ≤ b.costCap := by
  rw [Subgroup.index_eq_card]
  exact (bounds x _).1

theorem Numbering.countBound : (u.representatives c).length ≤ b.costCap :=
  (tails_spec _ _ _ _ _ (Tail.top c u.domain.member_iff)
    (transversalBound (x := x) c)).1

end Sheet

end Node

end GI.LogSquared.FrameRAM
end

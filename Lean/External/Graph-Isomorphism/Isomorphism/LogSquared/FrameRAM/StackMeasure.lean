module

public import Isomorphism.LogSquared.FrameRAM.LockContract
public import Isomorphism.LogSquared.FrameRAM.ScheduleBand
public import GIReduce.LogSquared.Positions.BlockMeasured

@[expose] public section

/-! # Read stack dimensions from the actual ordered list of cyclic jobs -/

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
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue
variable {N : Subgroup G} [N.Normal] [Finite A]

namespace Record
variable [Finite G] {b : ℕ} (z : Record M N b)

variable (v : Stacks.Host G)
open FrameTree.Levels


def stackCalls := z.requests.map fun q => (z.child q v).node

theorem stack_eq :
    (z.stackCalls v).map (fun a => a.v.d) = z.showGrade.stackDims := by
  rw [stackCalls,List.map_map]
  have he : (fun a : Node => a.v.d) ∘ (fun q => (z.child q v).node) =
      fun q : z.Key => (z.d.profile (z.d.stage z.H)).child q.val.1 :=
    funext fun q => z.childSize q v
  rw [he]
  let P := z.d.stage z.H
  let _ : ∀ i j, DecidableEq (Iso P.D i j) := fun _ _ => Classical.typeDecidableEq _
  let l := calls P.D (Sections.Scan.values N z.check z.ok z.s z.cap)
    (z.d.profile P) (List.finRange P.n)
  refine (List.attach_map_val (l := l) (f := fun q => (z.d.profile P).child q.1)).trans ?_
  dsimp +instances only [Sections.Presentation.stackDims, showGrade, Sections.Coordinates.install,
    Data.coordinates, Multiplicity.install, l, P]
  rfl

end Record
end Bands

end GI.LogSquared.FrameRAM
end

module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankEntry
public import Isomorphism.LogSquared.LightRAM.Selected

@[expose] public section

/-! # Install the unique ordered comparison and both computed choices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport

theorem Solves.positive (s : Solves) : Positive := by
  intro β Δ t h hk
  obtain ⟨r,hr,ok⟩ := s t h hk
  apply (normalForm h r hr ok).congr
  intro i
  apply congrArg (Solvable.reply (action (t i).a))
  let u := t i
  have e := compareRows_positive u.a.D u.layout u.model u.b u.left u.right
    u.main u.covers u.polar (hk i)
  refine Eq.trans ?_ e.symm
  exact GI.Service.Domain.Ordered.map_eq _ (u.reply.sound.trans
    (rawRows u.a.D u.layout u.model u.b u.left u.right u.main u.covers u.polar).sound.symm)

end Query
end ProductRead
end StackRead

namespace JobTape
open StackRead.ProductRead

theorem fromInterior (h : Query.FrameSolver) : JobTape.ReadsObserved :=
  fromPositive LightRAM.choices (Query.Solves.positive (Query.fromFrames h))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

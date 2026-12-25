module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankTask

@[expose] public section

/-! # Run rank comparisons on each reached offset without a separate span oracle -/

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
variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))


theorem calls (h : LightBoard Γ x) (m : LocalCharts Γ x) (z : PointBoard.Sizes Γ x)
    (rad : Num Γ r) (room : JobTape.Room Γ r)
    (f : Arithmetic s Γ) (act : Acts s Γ) (p : Query.Positive) : RankCalls s Γ := by
  intro β Δ e inc l _ g _ _ _
  exact compareAt (fun i => s (e i)) (h.pull inc) (m.pull inc) (z.pull inc) (rad.weaken inc)
    (room.pull inc) (Arithmetic.pull s f inc) (Acts.pull s act inc) l g p

end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

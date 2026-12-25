module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankPack

@[expose] public section

/-! # Read and transform a column of any stored stack, including recursive test vectors -/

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
attribute [local instance] rowBase rowTower
namespace Displayed
variable (h : Displayed Γ q) (x : ∀ i, (q i).Space)
include h

theorem unpack (hx : Word Γ (fun i => (q i).put (x i)))
    (j : ∀ i, Fin (q i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).vector ((q i).column (x i) (j i))) := by
  apply TowerReduction.assemble (fun i => (q i).b) h.field.size h.n
  intro β Δ e inc l hl
  let u := fun i => finProdFinEquiv (j (e i),l i)
  have hu : Num Δ (fun i => (u i).val) := hl.add ((h.n.weaken inc).mul (hj.weaken inc))
  apply (TowerReduction.extract (fun i => (q (e i)).spaceBasis) (h.field.size.weaken inc)
    (fun i => x (e i)) (hx.weaken inc) u hu).congr
  intro i
  exact congrArg (Elimination.row (Coordinates.fromBasis (q (e i)).c).tests)
    (coordinate _ _ _ _)

theorem transform (hx : Word Γ (fun i => (q i).put (x i)))
    (g : ∀ i, HeavyProduct (q i).a.D)
    (hg : Scan.Table Γ (fun i => action (q i).a (g i))) :
    Word Γ (fun i => (q i).put ((q i).call.task.action.act (g i) (x i))) := by
  apply h.build
  intro β Δ e inc j hj
  have c := (h.pull inc).unpack (fun i => x (e i)) (hx.weaken inc) j hj
  exact h.move inc (fun i => g (e i)) (hg.weaken inc)
    (fun i => (q (e i)).column (x (e i)) (j i)) c

theorem axes (j : ∀ i, Fin ((q i).k*(q i).n)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).put ((q i).spaceBasis (j i))) :=
  TowerReduction.axis (fun i => (q i).spaceBasis) h.field (h.rank.mul h.n) j hj

end Displayed

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

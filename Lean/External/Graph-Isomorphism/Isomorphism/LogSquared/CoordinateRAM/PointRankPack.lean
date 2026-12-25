module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankCoordinates

@[expose] public section

/-! # Flatten the displayed columns into a single cyclic vector -/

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

theorem readColumn (hx : Word Γ (fun i => (q i).frame (x i)))
    (j : ∀ i, Fin (q i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).vector ((q i).column (x i) (j i))) := by
  let a := fun i => (⟨(j i).val,by simp [columns]⟩ :
    Fin (columns (x i)).length)
  apply (Elimination.row_at (i := a) h.scalar.width hx hj).congr
  intro i
  exact congrArg (q i).vector (column_get (q i) (x i) (a i))

theorem build (hc : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (q (e i)).k, Num Δ (fun i => (j i).val) →
    Word Δ (fun i => (q (e i)).vector ((q (e i)).column (x (e i)) (j i)))) :
    Word Γ (fun i => (q i).put (x i)) := by
  apply TowerReduction.assemble (fun i => (q i).spaceBasis) h.field.size (h.rank.mul h.n)
  intro β Δ e inc j hj
  have z := h.pull inc
  obtain ⟨a,b⟩ := TowerReduction.splitIndex (n := fun i => (q (e i)).k) z.n j hj
  let f := fun i => finProdFinEquiv.symm (j i)
  have v := hc inc (fun i => (f i).1) a
  apply (TowerReduction.extract (fun i => (q (e i)).b) z.field.size
    _ v (fun i => (f i).2) b).congr
  intro i
  exact congrArg (Elimination.row (Coordinates.fromBasis (q (e i)).c).tests)
    (address _ _ _)

theorem pack (hx : Word Γ (fun i => (q i).frame (x i))) :
    Word Γ (fun i => (q i).put (x i)) := by
  apply h.build
  intro β Δ e inc j hj
  exact (h.pull inc).readColumn _ (hx.weaken inc) j hj

end Displayed

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

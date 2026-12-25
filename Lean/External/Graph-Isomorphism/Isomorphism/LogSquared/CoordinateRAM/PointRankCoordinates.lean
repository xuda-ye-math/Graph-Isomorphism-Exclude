module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankRoute

@[expose] public section

/-! # Use column-major storage for the stacked comparison over its actual target field -/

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
abbrev Input (t : Query) := Fin t.k → t.F
abbrev Space (t : Query) := Stack.Rows t.F t.V t.k
abbrev Scalars (t : Query) := End t.F t.Input

abbrev rowBase (t : Query) : Module t.Z t.Space :=
  Module.compHom _ (algebraMap t.Z t.F)
attribute [local instance] rowBase

abbrev rowTower (t : Query) : IsScalarTower t.Z t.F t.Space :=
  IsScalarTower.of_compHom _ _ _
attribute [local instance] rowTower

abbrev spaceBasis (t : Query) := Stack.rowBasis t.b t.k
abbrev matrices (t : Query) := Stack.matrices t.F t.k
abbrev spaceTape (t : Query) := Coordinates.fromBasis (ExtensionRows.tower t.c t.spaceBasis)
abbrev put (t : Query) := Elimination.row t.spaceTape.tests
abbrev column (t : Query) (x : t.Space) (j : Fin t.k) := x (Pi.single j 1)

theorem coordinate (t : Query) (x : t.Space) (j : Fin t.k) (l : Fin t.n) :
    t.spaceBasis.repr x (finProdFinEquiv (j,l)) = t.b.repr (t.column x j) l := by
  simp [spaceBasis,Stack.rowBasis,column]
  change LinearMap.toMatrix (Pi.basisFun t.F (Fin t.k)) t.b x l j = _
  rw [LinearMap.toMatrix_apply,Pi.basisFun_apply]

theorem address (t : Query) (x : t.Space) (i : Fin (t.k*t.n)) :
    t.b.repr (t.column x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 =
      t.spaceBasis.repr x i := by
  rw [← coordinate,Prod.mk.eta,Equiv.apply_symm_apply]

theorem column_get (t : Query) (x : t.Space) (j : Fin (columns x).length) :
    (columns x).get j = t.column x ⟨j.val,by simpa [columns] using j.isLt⟩ := by
  rw [List.get_eq_getElem]
  simp [columns,column]

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

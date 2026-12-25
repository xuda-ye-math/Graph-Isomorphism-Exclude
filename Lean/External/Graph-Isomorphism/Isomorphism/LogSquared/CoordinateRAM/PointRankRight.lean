module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankMove

@[expose] public section

/-! # Precomposition by a matrix unit copies its row-indexed source into its column-indexed output -/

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

theorem unitApply (t : Query) (a b j : Fin t.k) :
    t.matrices (finProdFinEquiv (a,b)) (Pi.single j 1) =
      if b = j then Pi.single a 1 else 0 := by
  have h := Basis.end_apply_apply (Pi.basisFun t.F (Fin t.k)) (a,b) j
  simp only [Pi.basisFun_apply] at h
  simpa only [matrices,Stack.matrices,Basis.reindex_apply,Equiv.symm_apply_apply] using h

abbrev byUnit (t : Query) (x : t.Space) (i : Fin (t.k*t.k)) : t.Space :=
  Stack.pre (V := t.V) (R := t.Input) (F := t.F) (MulOpposite.op (t.matrices i)) x

theorem column_unit (t : Query) (x : t.Space) (i : Fin (t.k*t.k)) (j : Fin t.k) :
    t.column (t.byUnit x i) j =
      if (finProdFinEquiv.symm i).2 = j then t.column x (finProdFinEquiv.symm i).1 else 0 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  change x (t.matrices (finProdFinEquiv (a,b)) (Pi.single j 1)) =
    if b = j then x (Pi.single a 1) else 0
  rw [unitApply]
  split <;> simp

namespace Displayed
variable (h : Displayed Γ q) (x : ∀ i, (q i).Space)
include h

theorem rightAct (hx : Word Γ (fun i => (q i).put (x i)))
    (l : ∀ i, Fin ((q i).k*(q i).k)) (hl : Num Γ (fun i => (l i).val)) :
    Word Γ (fun i => (q i).put ((q i).byUnit (x i) (l i))) := by
  obtain ⟨a,b⟩ := TowerReduction.splitIndex (n := fun i => (q i).k) h.rank l hl
  have v := h.unpack x hx (fun i => (finProdFinEquiv.symm (l i)).1) a
  have zero := Elimination.zero_row (fun i => (q i).tape.tests) h.scalar.width
  apply h.build
  intro β Δ e inc j hj
  apply (Word.iteEq (b.weaken inc) hj (v.weaken inc) (zero.weaken inc)).congr
  intro i
  simp only [column_unit,Fin.val_inj]
  split <;> rfl

end Displayed

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

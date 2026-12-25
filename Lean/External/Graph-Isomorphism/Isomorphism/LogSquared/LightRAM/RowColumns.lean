module

public import Isomorphism.LogSquared.LightRAM.RowEnd

@[expose] public section

/-! # Compute and recover the columns of a retained operator -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
attribute [local instance] RowCut.slotModule RowCut.slotTower
namespace View
variable {b : α → RowCut} (h : View aux Γ b)
include h

theorem axis (j : ∀ i, Fin (b i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (b i).row ((b i).subBasis (j i))) :=
  TowerReduction.axis _ h.visible.field h.k j hj

variable (T : ∀ i, RowEnd (b i).x.B.F (b i).U)

theorem packAt
    (w : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (b (e i)).k, Num Δ (fun i => (j i).val) →
        Word Δ (fun i => (b (e i)).row ((T (e i)).unop ((b (e i)).subBasis (j i))))) :
    Word Γ (fun i => (b i).endRow (T i)) := by
  apply TowerReduction.assemble (fun i => (b i).slotBasis)
    h.visible.field.size (h.k.mul h.k)
  intro β Δ e inc j hj
  obtain ⟨r,c⟩ := TowerReduction.splitIndex (h.k.weaken inc) j hj
  apply (TowerReduction.extract (b := fun i => (b (e i)).x.B.e)
    (fun i => (b (e i)).subBasis) (h.visible.field.size.weaken inc)
    _ (w inc (fun i => (j i).modNat) c) (fun i => (j i).divNat) r).congr
  intro i
  rw [RowCut.slotEntry]

theorem column (w : Word Γ (fun i => (b i).endRow (T i)))
    (j : ∀ i, Fin (b i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (b i).row ((T i).unop ((b i).subBasis (j i)))) := by
  apply TowerReduction.assemble (fun i => (b i).subBasis) h.visible.field.size h.k
  intro β Δ e inc l hl
  let s := fun i => finProdFinEquiv (l i,j (e i))
  have hs : Num Δ (fun i => (s i).val) := (hj.weaken inc).add ((h.k.weaken inc).mul hl)
  apply (TowerReduction.extract (b := fun i => (b (e i)).x.B.e)
    (fun i => (b (e i)).slotBasis) (h.visible.field.size.weaken inc) _
    (w.weaken inc) s hs).congr
  intro i
  rw [RowCut.slotEntry]
  change Elimination.row _ ((b (e i)).subBasis.repr
    ((T (e i)).unop ((b (e i)).subBasis (finProdFinEquiv.symm (s i)).2))
      (finProdFinEquiv.symm (s i)).1) = _
  simp only [s,Equiv.symm_apply_apply]

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

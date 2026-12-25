module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightEnd

@[expose] public section

/-! # Pack and extract the columns of a scalar test in the retained basis -/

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
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

open GI.FiniteAlgebra.ExtensionRows PointBoard.Correction
attribute [local instance] ground small fullTower smallTower

attribute [local instance] endModule endTower
namespace Physical
variable (h : Physical Γ q)
include h

theorem axis (j : ∀ i, Fin (q i).rs.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).smallRow ((q i).base (j i))) :=
  TowerReduction.axis _ h.field h.count j hj

variable (T : ∀ i, (q i).EndSpace)

theorem packAt
    (w : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (q (e i)).rs.length, Num Δ (fun i => (j i).val) →
        Word Δ (fun i => (q (e i)).smallRow ((T (e i)).unop ((q (e i)).base (j i))))) :
    Word Γ (fun i => (q i).endRow (T i)) := by
  apply TowerReduction.assemble (fun i => (q i).slotBasis)
    h.field.size (h.count.mul h.count)
  intro β Δ e inc j hj
  obtain ⟨r,c⟩ := TowerReduction.splitIndex (h.count.weaken inc) j hj
  apply (TowerReduction.extract (b := fun i => (q (e i)).s.field)
    (fun i => (q (e i)).base) (h.field.size.weaken inc)
    _ (w inc (fun i => (j i).modNat) c) (fun i => (j i).divNat) r).congr
  intro i
  rw [LightCall.slotEntry]

theorem column (w : Word Γ (fun i => (q i).endRow (T i)))
    (j : ∀ i, Fin (q i).rs.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).smallRow ((T i).unop ((q i).base (j i)))) := by
  apply TowerReduction.assemble (fun i => (q i).base) h.field.size h.count
  intro β Δ e inc l hl
  let s := fun i => finProdFinEquiv (l i,j (e i))
  have hs : Num Δ (fun i => (s i).val) := (hj.weaken inc).add ((h.count.weaken inc).mul hl)
  apply (TowerReduction.extract (b := fun i => (q (e i)).s.field)
    (fun i => (q (e i)).slotBasis) (h.field.size.weaken inc) _
    (w.weaken inc) s hs).congr
  intro i
  rw [LightCall.slotEntry]
  change Elimination.row _ ((q (e i)).base.repr
    ((T (e i)).unop ((q (e i)).base (finProdFinEquiv.symm (s i)).2))
      (finProdFinEquiv.symm (s i)).1) = _
  simp only [s,Equiv.symm_apply_apply]

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

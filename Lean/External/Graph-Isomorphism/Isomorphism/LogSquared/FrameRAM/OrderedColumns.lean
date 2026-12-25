module

public import Isomorphism.LogSquared.FrameRAM.OrderedEnd
public import Isomorphism.LogSquared.FrameRAM.OrderedVectors

@[expose] public section

/-! # Read and assemble induced operators column by column -/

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

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
namespace Read
variable {b : α → Sheet} (h : Read Γ b)
include h

theorem axis (j : ∀ i, Fin (b i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (b i).row ((b i).subBasis (j i))) :=
  TowerReduction.axis _ h.data.field h.k j hj

variable (T : ∀ i, RowEnd (b i).node.F (b i).U)

theorem packAt
    (w : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (b (e i)).k, Num Δ (fun i => (j i).val) →
        Word Δ (fun i => (b (e i)).row ((T (e i)).unop ((b (e i)).subBasis (j i))))) :
    Word Γ (fun i => (b i).endRow (T i)) := by
  apply TowerReduction.assemble (fun i => (b i).slotBasis)
    h.data.field.size (h.k.mul h.k)
  intro β Δ e inc j hj
  obtain ⟨r,c⟩ := TowerReduction.splitIndex (h.k.weaken inc) j hj
  apply (TowerReduction.extract (b := fun i => (b (e i)).node.B.field)
    (fun i => (b (e i)).subBasis) (h.data.field.size.weaken inc)
    _ (w inc (fun i => (j i).modNat) c) (fun i => (j i).divNat) r).congr
  intro i
  rw [Sheet.slotEntry]

theorem column (w : Word Γ (fun i => (b i).endRow (T i)))
    (j : ∀ i, Fin (b i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (b i).row ((T i).unop ((b i).subBasis (j i)))) := by
  apply TowerReduction.assemble (fun i => (b i).subBasis) h.data.field.size h.k
  intro β Δ e inc l hl
  let s := fun i => finProdFinEquiv (l i,j (e i))
  have hs : Num Δ (fun i => (s i).val) := (hj.weaken inc).add ((h.k.weaken inc).mul hl)
  apply (TowerReduction.extract (b := fun i => (b (e i)).node.B.field)
    (fun i => (b (e i)).slotBasis) (h.data.field.size.weaken inc) _
    (w.weaken inc) s hs).congr
  intro i
  rw [Sheet.slotEntry]
  change Elimination.row _ ((b (e i)).subBasis.repr
    ((T (e i)).unop ((b (e i)).subBasis (finProdFinEquiv.symm (s i)).2))
      (finProdFinEquiv.symm (s i)).1) = _
  simp only [s,Equiv.symm_apply_apply]

end Read


end Sheet

end Node

end GI.LogSquared.FrameRAM
end

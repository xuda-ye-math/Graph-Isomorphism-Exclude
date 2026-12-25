module

public import Isomorphism.LogSquared.FrameRAM.OrderedColumns

@[expose] public section

/-! # Multiply the induced matrices using the right-action convention -/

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

variable (T : ∀ i, RowEnd (b i).node.F (b i).U)

set_option maxHeartbeats 800000 in
theorem unpack (w : Word Γ (fun i => (b i).endRow (T i))) :
    Word Γ (fun i => (b i).operation (T i)) := by
  let c := fun i => (b i).node.B.field
  let d := fun i => (b i).subBasis
  let f := fun i => (T i).unop
  let S := fun i j => f i (d i j)
  have tab : NativeEntries c d Γ S := by
    intro β Δ e inc j r hj hr
    have v := h.pull inc
    exact TowerReduction.extract (b := fun i => c (e i)) (fun i => d (e i))
      (h.data.field.size.weaken inc) _
      (v.column (fun i => T (e i)) (w.weaken inc) j hj) r hr
  have a := PointBoard.Correction.imageWord c d h.k h.data.field.size f (digits c d h.data.field S tab)
  apply a.congr
  intro i
  dsimp only [Sheet.operation,Sheet.subChart,Sheet.subPrime,c,d,f]
  rw [expandedBasis,Coordinates.readBasis_eq,Coordinates.readBasis_eq,tower_tests]
  exact congrArg (fun l => Elimination.rows (Transport.expanded
    (Coordinates.fromBasis (b i).node.B.field) (Coordinates.fromBasis (b i).subBasis)).tests
      (l.map (T i).unop)) (tower_rows (b i).node.B.field (b i).subBasis).symm

theorem eval (w : Word Γ (fun i => (b i).endRow (T i)))
    (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).row (v i))) :
    Word Γ (fun i => (b i).row ((T i).unop (v i))) :=
  Operators.eval (fun i => (b i).subChart) (fun i => (b i).subChart.tests)
    (fun i => (T i).unop.restrictScalars (ZMod (b i).node.p)) v
    h.data.field.prime h.width h.width h.basis (h.unpack T w) hv

theorem identityRow : Word Γ (fun i => (b i).endRow 1) := by
  apply h.packAt
  intro β Δ e inc j hj
  exact (h.pull inc).axis j hj

theorem multiply (S : ∀ i, RowEnd (b i).node.F (b i).U)
    (ht : Word Γ (fun i => (b i).endRow (T i))) (hs : Word Γ (fun i => (b i).endRow (S i))) :
    Word Γ (fun i => (b i).endRow (T i * S i)) := by
  apply h.packAt
  intro β Δ e inc j hj
  have v := h.pull inc
  exact v.eval (fun i => S (e i)) (hs.weaken inc) _
    (v.column (fun i => T (e i)) (ht.weaken inc) j hj)

end Read


end Sheet

end Node

end GI.LogSquared.FrameRAM
end

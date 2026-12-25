module

public import Isomorphism.LogSquared.LightRAM.RowColumns

@[expose] public section

/-! # Evaluation and multiplication in the opposite endomorphism algebra -/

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

variable (T : ∀ i, RowEnd (b i).x.B.F (b i).U)

set_option maxHeartbeats 800000 in
theorem unpack (w : Word Γ (fun i => (b i).endRow (T i))) :
    Word Γ (fun i => (b i).operation (T i)) := by
  let c := fun i => (b i).x.B.e
  let d := fun i => (b i).subBasis
  let f := fun i => (T i).unop
  let S := fun i j => f i (d i j)
  have tab : NativeEntries c d Γ S := by
    intro β Δ e inc j r hj hr
    have v := h.pull (Δ := Δ) e inc.port inc.value
    exact TowerReduction.extract (b := fun i => c (e i)) (fun i => d (e i))
      (h.visible.field.size.weaken inc) _
      (v.column (fun i => T (e i)) (w.weaken inc) j hj) r hr
  have a := PointBoard.Correction.imageWord c d h.k h.visible.field.size f (digits c d h.visible.field S tab)
  apply a.congr
  intro i
  dsimp only [RowCut.operation,RowCut.rows,RowCut.subPrime,c,d,f]
  rw [expandedBasis,Coordinates.readBasis_eq,Coordinates.readBasis_eq,tower_tests]
  exact congrArg (fun l => Elimination.rows (Transport.expanded
    (Coordinates.fromBasis (b i).x.B.e) (Coordinates.fromBasis (b i).subBasis)).tests
      (l.map (T i).unop)) (tower_rows (b i).x.B.e (b i).subBasis).symm

theorem eval (w : Word Γ (fun i => (b i).endRow (T i)))
    (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).row (v i))) :
    Word Γ (fun i => (b i).row ((T i).unop (v i))) :=
  Operators.eval (fun i => (b i).rows) (fun i => (b i).rows.tests)
    (fun i => (T i).unop.restrictScalars (ZMod (b i).x.B.p)) v
    h.visible.data.prime h.width h.width h.basis (h.unpack T w) hv

theorem identityRow : Word Γ (fun i => (b i).endRow 1) := by
  apply h.packAt
  intro β Δ e inc j hj
  exact (h.pull (Δ := Δ) e inc.port inc.value).axis j hj

theorem multiply (S : ∀ i, RowEnd (b i).x.B.F (b i).U)
    (ht : Word Γ (fun i => (b i).endRow (T i))) (hs : Word Γ (fun i => (b i).endRow (S i))) :
    Word Γ (fun i => (b i).endRow (T i * S i)) := by
  apply h.packAt
  intro β Δ e inc j hj
  have v := h.pull (Δ := Δ) e inc.port inc.value
  exact v.eval (fun i => S (e i)) (hs.weaken inc) _
    (v.column (fun i => T (e i)) (ht.weaken inc) j hj)

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

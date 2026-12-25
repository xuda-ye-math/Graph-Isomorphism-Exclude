module

public import Isomorphism.LogSquared.LightRAM.RowPreserve

@[expose] public section

/-! # Restrict the preserving coefficients to the retained space -/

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

theorem restrict (u : ∀ i, preserving (b i).x.N.C (b i).U)
    (hu : Word Γ (fun i => (b i).x.algebraRow (u i).val)) :
    Word Γ (fun i => (b i).endRow ((b i).restrict (u i))) := by
  apply h.packAt
  intro β Δ e inc j hj
  have a := h.pull (Δ := Δ) e inc.port inc.value
  have w := a.expand _ (a.axis j hj)
  have g := a.visible.applyCoefficient (fun i => op (u (e i)).val)
    (fun i => ((b (e i)).subBasis (j i)).val)
    ((hu.weaken inc).congr fun i => (b (e i)).x.toOpposite _)
    (w.congr fun i => (b (e i)).x.vector_eq _)
  apply a.contract
  exact g.congr fun i => ((b (e i)).x.vector_eq _).symm

theorem induced : Archive.Visible Γ (fun i => (b i).endRow) (fun i => (b i).induced) := by
  let m := fun i => (b i).lifted.length
  have v := h.lifted
  exact Archive.map (fun i => (b i).lifted) (fun i => (b i).restrict)
    v.count ((h.liftFin m).restrict (fun z => (b z.1).lifted.get z.2) v.entries)

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

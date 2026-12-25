module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightColumns

@[expose] public section

/-! # Compute the right regular action column by column in the original ambient space -/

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

theorem identity : Word Γ (fun i => (q i).endRow 1) := by
  apply h.packAt
  intro β Δ e inc j hj
  exact (h.pull inc).axis j hj

theorem rightAction (g : ∀ i, (q i).l.Eligible (q i).u)
    (hg : Scan.Table Γ (fun i => (q i).a.fullAction (g i).val))
    (T : ∀ i, (q i).EndSpace) (ht : Word Γ (fun i => (q i).endRow (T i))) :
    Word Γ (fun i => (q i).endRow ((Scalar.regular (q i).E).action.act (g i) (T i))) := by
  apply h.packAt
  intro β Δ e inc j hj
  have r := h.pull inc
  have w := r.column (fun i => T (e i)) (ht.weaken inc) j hj
  let v := fun i => (T (e i)).unop ((q (e i)).base (j i))
  have a := r.expand v (w.congr fun i => ((q (e i)).row_eq _).symm)
  have b := r.move (fun i => (g (e i)).val) (hg.weaken inc) (fun i => (v i).val) a
  let u := fun i => ((Scalar.regular (q (e i)).E).action.act (g (e i))
    (T (e i))).unop ((q (e i)).base (j i))
  have d := r.contract u (b.congr fun i =>
    congrArg (q (e i)).vector ((q (e i)).right_apply (g (e i)) (T (e i)) _).symm)
  exact d.congr fun i => (q (e i)).row_eq _

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

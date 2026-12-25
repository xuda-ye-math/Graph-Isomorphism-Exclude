module

public import Isomorphism.LogSquared.LightRAM.RowChild

@[expose] public section

/-! # Identify both occurrences of the prime correcting unit -/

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

theorem RowCut.selected (b : RowCut) : b.Selected := by
  intro g hg
  let m : b.M := ⟨g.val,g.property.1⟩
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp
    ((b.x.N.D.primeStabilizes_iff b.x.B.e b.x.N.a b.x.N.b b.rs b.spans m).mpr g.property)
  let corr := b.x.N.D.primeCorrection b.x.B.e b.x.N.a b.x.N.b b.rs b.rs g.val
  change corr = some u at hu
  let _ := b.x.N.A.ambientEq
  change corr = some (if g = 1 then 1 else corr.getD 1)
  rw [ite_eq_right hg,hu]
  rfl

theorem choices : Choices := ⟨RowCut.selected,Win.unit_test⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
end


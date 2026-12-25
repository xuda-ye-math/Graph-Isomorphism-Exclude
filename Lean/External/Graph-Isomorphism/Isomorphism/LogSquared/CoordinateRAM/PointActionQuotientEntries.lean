module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionQuotient

@[expose] public section

/-! # Read every entry of a descended operator under arbitrary register inclusions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))



variable (U : ∀ b, End (y b).N.powerBase.K (rowSpace (y b) (i b)))

set_option maxHeartbeats 580000 in
theorem pullLift (a : Lifted Γ i U) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) :
    Lifted Δ (fun j => i (e j)) (fun j => U (e j)) := by
  unfold Lifted at a ⊢
  refine ⟨fun j => a.choose (e j),?_,?_⟩
  · have t := Word.weaken (Γ := Γ) (Δ := Δ) (e := e) a.choose_spec.1 inc
    exact t
  · exact fun j => a.choose_spec.2 (e j)

include h hi in
theorem descendEntries (a : Lifted Γ i U) :
    TensorEntry.Coefficients (fun b => nativeBasis (y b) (i b)) Γ
      (fun b => (y b).D.scalarBasis) U := by
  intro β Δ e inc r hr t hs
  have ht := pullLift i U a inc
  exact liftEntry (h.pull e inc) (fun j => i (e j)) (hi.weaken inc) (fun j => U (e j))
    ht r t hr hs

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

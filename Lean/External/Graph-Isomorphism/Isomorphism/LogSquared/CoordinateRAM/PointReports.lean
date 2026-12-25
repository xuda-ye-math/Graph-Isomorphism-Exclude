module

public import Isomorphism.LogSquared.CoordinateRAM.PointAbove

@[expose] public section

/-! # Obtain all projected replies from the lifted solver on the actual jobs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape

def Reports : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      DispatchRow.Readable Γ (fun b => delivery (y b) (i b) (q b))

theorem observe (u : Reports) : ReadsObserved := by
  intro α Γ y h l r hr g q v
  have e := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at e
  exact DispatchRow.read e (boardTests y h l r hr g) (PermList.count g)
    (u y h l r hr g q v)

theorem recoverFromReports (u : Reports) : JobTape.ReadsObserved := observe u

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankCalls

@[expose] public section

/-! # Supply checked rank calls from the visible scheduled frames -/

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
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))



open PointBoard GI.RAM.First.Quartic.Inflation.Affine.Mixed
open StackRead.ProductRead

theorem scheduledRanks (p : Query.Positive) : RankOnly := by
  intro α Γ y h l r hr cut q v t _
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  have z := supplyLightBoard h r hr cut q t
  have a := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at a
  have m : LocalCharts Γ (fun i => (delivery (y i) (r i) (q i)).board) := by
    rw [← funext (fun i => (a i).same)]
    exact localCharts h r hr
  have w : ForwardAction r q Γ := forwardFromTensor r q actualTensor h hr cut t
  unfold ForwardAction at w
  let s := fun i => setup (y i) (r i) (q i)
  have f := sizes h r hr (fun i => (a i).same) z.names
  unfold RankRequests
  with_reducible_and_instances
    exact StackRead.ProductRead.calls s z m f (widthRead h) (squareRoom h)
      (arithmetic r q h v) w p

theorem fromPositive (ch : LightRAM.Choices) (p : Query.Positive) : JobTape.ReadsObserved :=
  fromRanks ch (scheduledRanks p)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackSamples

@[expose] public section

/-! # Compute the shifted lists at every reached job using one common action -/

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
open PointBoard PointBoard.BranchPlan

variable {y : α → ChiefJob} (r : ∀ i, Index (y i)) (q : ∀ i, LinePair (y i) (r i))

def ForwardAction (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  StackRead.Acts (d := fun i => (schedule (y i) (r i) (q i)).program)
    (u := fun i => stored (y i) (r i) (q i)) (w := fun i => work (y i) (r i) (q i))
    (fun i => setup (y i) (r i) (q i)) Γ

def RankRequests (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  StackRead.RankCalls (d := fun i => (schedule (y i) (r i) (q i)).program)
    (u := fun i => stored (y i) (r i) (q i)) (w := fun i => work (y i) (r i) (q i))
    (fun i => setup (y i) (r i) (q i)) Γ

set_option maxHeartbeats 650000 in
theorem motions (h : ChartData Γ y) (hr : Num Γ (fun i => (r i).val))
    (cut : PermList Γ (fun i => cutRows (y i) (r i))) (v : SampleChart.Views Γ r q)
    (t : CoverTests Γ (fun i => (delivery (y i) (r i) (q i)).board))
    (a : ForwardAction r q Γ) (k : RankRequests r q Γ) : MotionCalls r q Γ := by
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  let s := fun i => setup (y i) (r i) (q i)
  have f := arithmetic r q h v
  have p := sampleSeeds r q v
  unfold ForwardAction at a
  unfold RankRequests at k
  unfold MotionCalls
  intro _ β Δ e inc l vis g mem hg offset
  have z := deliveryComplements h r hr cut q t inc vis
  exact StackRead.atOffset (d := fun i => (schedule (y (e i)) (r (e i)) (q (e i))).program)
    (u := fun i => stored (y (e i)) (r (e i)) (q (e i)))
    (w := fun i => work (y (e i)) (r (e i)) (q (e i)))
    (fun i => s (e i)) l g (StackRead.Arithmetic.pull s f inc) (StackRead.Seeds.pull s p inc)
    (StackRead.Acts.pull s a inc) (t.toLengths.total.weaken inc) z offset (k inc l vis g mem hg offset)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

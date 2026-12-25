module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionDirect

@[expose] public section

/-! # Use the projected tensor operator for every ambient lift of a scheduled job -/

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


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

variable {y : α → ChiefJob}
    (r : ∀ i, Index (y i)) (q : ∀ i, LinePair (y i) (r i))

theorem nativeRead (read : ReadsTensor)
    (h : ChartData Γ y) (hr : Num Γ (fun i => (r i).val))
    (cut : PermList Γ (fun i => cutRows (y i) (r i))) :
    StackRead.Packet.reads (fun i => directPacket (y i) (r i)) Γ := by
  unfold StackRead.Packet.reads
  dsimp only [directPacket]
  intro g hg v hv
  have hw : Word Γ (fun i => SampleChart.encode (y i) (r i) (v i)) :=
    hv.congr fun i => (sample_eq (y i) (r i) (v i)).symm
  exact (read y h r hr cut g hg v hw).congr fun i => sample_eq (y i) (r i) (ambientOperator (y i) (r i) (g i) (v i))

theorem forwardFromTensor (read : ReadsTensor)
    (h : ChartData Γ y) (hr : Num Γ (fun i => (r i).val))
    (cut : PermList Γ (fun i => cutRows (y i) (r i)))
    (t : CoverTests Γ (fun i => (delivery (y i) (r i) (q i)).board)) :
    ForwardAction r q Γ := by
  unfold ForwardAction
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  apply StackRead.fromPacket (d := fun i => (schedule (y i) (r i) (q i)).program)
    (u := fun i => stored (y i) (r i) (q i)) (w := fun i => work (y i) (r i) (q i))
    (fun i => setup (y i) (r i) (q i)) t
  intro β Δ e inc
  have eq := funext (fun i : β => (scheduledPacket (y (e i)) (r (e i)) (q (e i))).trans
    (directPacket_eq (y (e i)) (r (e i))))
  rw [eq]
  exact nativeRead (fun i => r (e i)) read (h.pull e inc) (hr.weaken inc) (cut.weaken inc)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

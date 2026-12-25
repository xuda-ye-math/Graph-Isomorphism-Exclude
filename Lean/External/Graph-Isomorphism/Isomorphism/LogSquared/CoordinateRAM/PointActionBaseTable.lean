module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionDirectAxis

@[expose] public section

/-! # Embed readable matrix units directly at the requested active position -/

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


variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)


include h ha

theorem baseTable (r s : ∀ b, Fin (SlotFrame.size (y b).D (a b)))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.ambientRows)
      (fun b => Tape.axisMatrix (y b).D (a b) (r b) (s b)) := by
  let d := layers h
  let _ : ∀ b, Nontrivial ((y b).D.movingSpace (a b)) := fun b => SlotFrame.positive (y b).D (a b)
  have hx := CornerPlay.readUnit (slotRing d a ha) (slotDim d a ha) (slotSpace d a ha)
    (fun b => SlotFrame.column (y b).D (a b)) r s hr hs
  let T := fun b => Physical.baseUnit (y b).D (a b) (r b) (s b)
  exact d.nativeTable (fun b => (y b).D.refinement.algebra (.inl (a b)) (T b))
    (slotPush d a ha T hx)

theorem basePair (r s : ∀ b, Fin (SlotFrame.width (y b).D (a b)))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => (y b).N.ambientRows ×ˢ (y b).N.ambientRows)
      (fun b => Tape.pairAxis (y b).D (a b) (r b) (s b)) := by
  have m := slotDim (layers h) a ha
  obtain ⟨rr,rt⟩ := TensorPlay.halves m r hr
  obtain ⟨sr,st⟩ := TensorPlay.halves m s hs
  have n := h.data.ambientLength (fun b => (y b).D)
  exact Spectral.Table.tensor (h.data.scalarBasis (fun b => (y b).D)) n n
    (baseTable h a ha _ _ rr sr) (baseTable h a ha _ _ rt st)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

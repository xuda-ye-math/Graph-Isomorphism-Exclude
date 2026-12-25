module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionBaseTable
public import Isomorphism.LogSquared.CoordinateRAM.PointActionLinearTable

@[expose] public section

/-! # Carry a readable local fourth-power endomorphism into the full ambient block -/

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

theorem axisTable (r s : ∀ b, Fin (SlotFrame.extent (y b).D (a b)))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
      (fun b => Tape.directMap (y b).D (a b)
        (TensorIndex.axisUnit (SlotFrame.tensorBasis (y b).D (a b)) (r b) (s b))) := by
  have m := slotDim (layers h) a ha
  obtain ⟨rr,rt⟩ := TensorPlay.halves (m.mul m) r hr
  obtain ⟨sr,st⟩ := TensorPlay.halves (m.mul m) s hs
  have n := h.data.ambientLength (fun b => (y b).D)
  have t := Spectral.productLength n n
  apply Word.congr (Spectral.Table.tensor (h.data.scalarBasis (fun b => (y b).D)) t t
    (basePair h a ha _ _ rr sr) (basePair h a ha _ _ rt st))
  intro b
  exact congrArg (Spectral.encode (y b).D.scalarBasis (y b).N.fourthRows)
    (Tape.direct_axis (y b).D (a b) (r b) (s b)).symm

theorem directTable (A : ∀ b, Physical.ActiveEnd (y b).D (a b))
    (ht : OldTape.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => SlotFrame.tensorBasis (y b).D (a b)) A) :
    BlockTable Γ (y := y) a A := by
  have d := slotDim (layers h) a ha
  refine OldTape.linearTable (b := fun b => SlotFrame.tensorBasis (y b).D (a b))
    (rs := fun b => (y b).N.fourthRows) (h.data.scalarBasis (fun b => (y b).D))
    ((d.mul d).mul (d.mul d)) (layers h).fourthLength
    (fun b => Tape.directMap (y b).D (a b)) A ht ?_
  intro β Δ e inc
  exact axisTable (h.pull e inc) (fun z => a (e z)) (ha.weaken inc)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

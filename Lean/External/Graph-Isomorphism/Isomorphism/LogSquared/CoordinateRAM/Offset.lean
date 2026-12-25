module

public import Isomorphism.LogSquared.CoordinateRAM.Blocks
public import GIReduce.LogSquared.Coordinates.SpectralTest
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Images

@[expose] public section

/-! # The fixed spectral digit inside the longer physical row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

section
variable (z : ChiefJob) (k : Fin z.D.lineSlots.length)

def lineAt : Fin (axes z).length :=
  ⟨z.D.activeRows.length * 4 + k.val,by
    simp only [axes,Physical.axes,GI.Vector.Affine.Frame.Chief.axes,Digit.axes,
      List.length_map,List.length_append,List.length_product,List.length_finRange]
    omega⟩

theorem lineAt_eq : (axes z).get (lineAt z k) = .inl (.inr (z.D.lineSlots.get k)) := by
  simp only [axes,Physical.axes,GI.Vector.Affine.Frame.Chief.axes,Digit.axes,lineAt,
    List.get_eq_getElem]
  rw [List.getElem_append_left (by
    simp only [List.length_map,List.length_append,List.length_product,List.length_finRange]
    omega), List.getElem_map, List.getElem_append_right (by
    simp only [List.length_map,List.length_product,List.length_finRange, Nat.le_add_right]),
    List.getElem_map]
  simp [List.length_product]

abbrev lineDigit := Physical.spectral z.D z.covers z.main

theorem offset (i : Index z) :
    ((positions z).get i ((axes z).get (lineAt z k))).val =
      (lineDigit z i (z.D.lineSlots.get k)).val :=
  congrArg (fun a => ((positions z).get i a).val) (lineAt_eq z k)

end

include h
theorem readableLine (w : Widths Γ y) (i : ∀ b, Index (y b))
    (k : ∀ b, Fin (y b).D.lineSlots.length)
    (hi : Num Γ (fun b => (i b).val)) (hk : Num Γ (fun b => (k b).val)) :
    Num Γ (fun b => (lineDigit (y b) (i b) ((y b).D.lineSlots.get (k b))).val) :=
  (digit h w i (fun b => lineAt (y b) (k b)) hi
    (((layers h).activeLength.mul (Num.const Γ 4)).add hk)).congr
      fun b => offset (y b) (k b) (i b)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

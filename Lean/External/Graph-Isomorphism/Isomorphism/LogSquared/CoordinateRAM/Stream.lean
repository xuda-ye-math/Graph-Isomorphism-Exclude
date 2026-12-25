module

public import Isomorphism.LogSquared.CoordinateRAM.Digits

@[expose] public section

/-! # Reading a radix by scanning the three blocks of coordinates -/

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

abbrev subWidth (y : ChiefJob) (i : y.D.activeSlots) := (Physical.active y.D i).count
abbrev extraWidth (y : ChiefJob) (i : y.D.activeSlots) :=
  (Physical.extra y.D y.covers y.main i).count

def four (k : ℕ) := (List.finRange 4).flatMap (fun _ => Codec.nat.put k)

private theorem four_map {X : Type} (l : List X) (k : X → ℕ) :
    ((l ×ˢ List.finRange 4).flatMap (fun p => Codec.nat.put (k p.1))) =
      l.flatMap (fun i => four (k i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.product_cons,List.flatMap_append,ih,List.flatMap_map,List.flatMap_cons]
    rfl

theorem stream (y : ChiefJob) :
    fields ((axes y).map (radix y)) =
      (y.D.activeRows.flatMap (fun i => four (subWidth y i)) ++
        fields (y.D.lineSlots.map y.D.lineCount)) ++
        fields (y.D.activeRows.map (extraWidth y)) := by
  simp only [axes,Physical.axes,GI.Vector.Affine.Frame.Chief.axes,Digit.axes,
    fields,List.flatMap_map,List.flatMap_append]
  rw [← four_map]
  rfl

theorem widths_of_stream
    (hw : Word Γ (fun b => fields ((axes (y b)).map (radix (y b))))) : Widths Γ y := by
  intro β Δ e inc j hj
  apply ((hw.weaken inc).field hj).congr
  intro b
  rw [field_fields _ _ (by rw [List.length_map]; exact (j b).isLt),
    List.getElem_map,List.get_eq_getElem]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

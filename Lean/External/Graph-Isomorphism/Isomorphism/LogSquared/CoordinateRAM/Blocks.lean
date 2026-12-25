module

public import Isomorphism.LogSquared.CoordinateRAM.Stream

@[expose] public section

/-! # The fixed spectral block and the two active blocks -/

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

abbrev ActiveValues (Γ : Formula.Context α) (y : α → ChiefJob)
    (f : ∀ b, (y b).D.activeSlots → ℕ) :=
  Num (Γ.bindFin (fun b => (y b).D.activeRows.length))
    (fun z => f z.1 ((y z.1).D.activeRows.get z.2))

private theorem four_word {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun b => four (k b)) :=
  hk.put.append (hk.put.append (hk.put.append (hk.put.append (Word.const Γ []))))

include h
theorem spectral :
    Word Γ (fun b => fields ((y b).D.lineSlots.map (y b).D.lineCount)) :=
  let n := fun b => (y b).D.lineSlots.length
  Restrict.map_fields_word (l := fun b => (y b).D.lineSlots)
    (f := fun b => (y b).D.lineCount) (layers h).lineLength
    (((layers h).liftFin n).widthAt (j := Sigma.snd) (Num.finIndex Γ n))

theorem widths (a : ActiveValues Γ y (fun b => subWidth (y b)))
    (t : ActiveValues Γ y (fun b => extraWidth (y b))) : Widths Γ y := by
  have x := (layers h).activeLength
  have left := Restrict.flatMap_word (l := fun b => (y b).D.activeRows)
    (f := fun b i => four (subWidth (y b) i)) x (four_word a)
  have right := Restrict.map_fields_word (l := fun b => (y b).D.activeRows)
    (f := fun b => extraWidth (y b)) x t
  intro β Δ e inc j hj
  exact widths_of_stream (y := y) (((left.append (spectral h)).append right).congr
    (fun b => (stream (y b)).symm)) e inc j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

module

public import Isomorphism.First.Quartic.Ordinary.RowReturn.Sources
public import Isomorphism.First.Quartic.Ordinary.LayerPair.Blocks

@[expose] public section

/-!
# Reading two adjacent tables from the square action

The restricted source acts by its inclusion in the original cover.
Expansion gives exactly the ordered, adjacent pair format used by
the outer row dialogue. The empty answer keeps its single-bit tag.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked GI.Faithful.Linked.Presented
open GI.RAM.ShortRead

namespace Instance

variable {b : Bool} (x : Instance b)

theorem square_eq (w : GeneratorCoset (x.source.D × x.source.D)) :
    Layers.Pair.joined (value x.act w).1 (value x.act w).2 =
      Pullback.coset (Side.ambient x.display).action w := by
  simp only [Layers.Pair.joined,value,List.map_map]
  rfl

end Instance

namespace Measured

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
    (h : Measured Γ x)
include h

theorem scatter (z : ∀ i, Answer ((x i).source.D × (x i).source.D))
    (hz : Word Γ (fun i => Pullback.reply (Side.ambient (x i).display).action (z i))) :
    Word Γ (fun i => reply (x i).s (x i).w (z i)) := by
  let w := fun i => (z i).getD ⟨[],1⟩
  let p := fun i => value (x i).act (w i)
  have hw := Pullback.content (fun i => (Side.ambient (x i).display).action)
    z (h.data.degree.add h.data.degree) hz
  have hp := Layers.Pair.expand (l := fun i => (p i).1) (r := fun i => (p i).2)
    h.data.degree (hw.congr fun i => ((x i).square_eq (w i)).symm)
  apply (hz.iteTop ((Word.bit Γ true).append hp) (Word.bit Γ false)).congr
  intro i
  dsimp only [p,w]
  cases z i <;> rfl

end Measured

end GI.Quartic.OrdinaryRAM.Regular.Rows


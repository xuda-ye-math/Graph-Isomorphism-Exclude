module

public import Isomorphism.LogSquared.LocalRAM.Ambient

@[expose] public section

/-!
# Returning to the ordered two-column encoding of the row stage
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Faithful.Linked.Presented
open GI.Quartic.OrdinaryRAM.Regular (visibleUpper)

variable {α : Type} {Γ : Context α} {p : α → Panel}
    {A B : ∀ i, (p i).x.Side}

open GI.Faithful.Linked GI.Quartic.OrdinaryRAM.Regular

abbrev encoded (p : Panel) (z : Answer (p.G × p.G)) :=
  (Rows.code p.m).option.put (z.map (Rows.value p.u))

theorem joined (p : Panel) (w : GeneratorCoset (p.G × p.G)) :
    Layers.Pair.joined (Rows.value p.u w).1 (Rows.value p.u w).2 =
      Pullback.coset (Side.ambient p.x).action w := by
  simp only [Layers.Pair.joined,Rows.value,List.map_map]
  rfl

theorem scatter (h : Panel.Known Γ p) (z : ∀ i, Answer ((p i).G × (p i).G))
    (hz : Word Γ (fun i => Pullback.reply (Side.ambient (p i).x).action (z i))) :
    Word Γ (fun i => encoded (p i) (z i)) := by
  let w := fun i => (z i).getD ⟨[],1⟩
  let pair := fun i => Rows.value (p i).u (w i)
  have hw := Pullback.content (fun i => (Side.ambient (p i).x).action) z
    (h.degree.add h.degree) hz
  have hp := Layers.Pair.expand (l := fun i => (pair i).1) (r := fun i => (pair i).2)
    h.degree (hw.congr fun i => (joined (p i) (w i)).symm)
  apply (hz.iteTop ((Word.bit Γ true).append hp) (Word.bit Γ false)).congr
  intro i
  dsimp only [pair,w]
  cases z i <;> rfl

end Bilateral
end GI.LogSquared.Wide.Wire
end

module

public import Isomorphism.LogSquared.LocalRAM.RowCodes

@[expose] public section

/-! # The same two-block decoder works for both row widths -/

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

namespace Row

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

theorem shortColumns (h : Panel.Known Γ (fun i => (x i).smallLeft))
    (z : ∀ i, (x i).shortState)
    (hz : Word Γ (fun i => (x i).shortCode (some (z i)))) :
    Word Γ (fun i => Pullback.coset (x i).shortNumber.action (z i)) ∧
    Word Γ (fun i => Pullback.coset ((x i).left.E.permutation.comp ((x i).left.left (x i).right)) (z i)) ∧
    Word Γ (fun i => Pullback.coset ((x i).right.E.permutation.comp ((x i).left.right (x i).right)) (z i)) := by
  have word : Word Γ (fun i => Pullback.coset (x i).shortNumber.action (z i)) :=
    (hz.drop (Num.const _ 1)).congr (fun _ => rfl)
  exact ⟨word,Paired.split (fun i => (x i).left.E.permutation.comp ((x i).left.left (x i).right))
    (fun i => (x i).right.E.permutation.comp ((x i).left.right (x i).right)) z (h.topDegree.add h.marks) word⟩

theorem longColumns (h : Panel.Known Γ (fun i => (x i).largeLeft))
    (z : ∀ i, (x i).longState)
    (hz : Word Γ (fun i => (x i).longCode (some (z i)))) :
    Word Γ (fun i => Pullback.coset (x i).longNumber.action (z i)) ∧
    Word Γ (fun i => Pullback.coset ((x i).longLeft.presented.permutation.comp (x i).longFirst) (z i)) ∧
    Word Γ (fun i => Pullback.coset ((x i).longRight.presented.permutation.comp (x i).longSecond) (z i)) := by
  have word : Word Γ (fun i => Pullback.coset (x i).longNumber.action (z i)) :=
    (hz.drop (Num.const _ 1)).congr (fun _ => rfl)
  exact ⟨word,Paired.split (fun i => (x i).longLeft.presented.permutation.comp (x i).longFirst)
    (fun i => (x i).longRight.presented.permutation.comp (x i).longSecond) z (h.topDegree.add h.marks) word⟩

end Row

end Bilateral
end GI.LogSquared.Wide.Wire
end

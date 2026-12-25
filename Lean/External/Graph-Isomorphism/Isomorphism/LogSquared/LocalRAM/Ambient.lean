module

public import Isomorphism.LogSquared.LocalRAM.Basis

@[expose] public section

/-! # Recovery in the original product, including the invisible kernel -/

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

open GI.Faithful.Linked GI.Faithful.Linked.Presented
open GI.Quartic.OrdinaryRAM.Regular (visibleUpper)

variable {α : Type} {Γ : Context α} {p : α → Panel}
    {A B : ∀ i, (p i).x.Side}

namespace Basis

variable (h : Basis Γ p A B)
include h

theorem pull (z : ∀ i, Answer
      (((p i).Q × Perm (p i).n) × ((p i).Q × Perm (p i).n)))
    (hz : Word Γ (fun i => Pullback.reply (square (p i)) (z i))) :
    Word Γ (fun i => Pullback.reply (Side.ambient (p i).x).action
      (Tables.shrink (Side.ambient (p i).x) (((A i).original (B i)).pullAnswer 1 (z i)))) := by
  let m := h.panel.degree.add h.panel.degree
  let n := h.panel.topDegree.add h.panel.marks
  exact Paired.pull (fun i => Side.ambient (p i).x) (fun i => square (p i))
    (fun i => Wreath.square_injective _ (Side.joint_injective (p i).x))
    (fun i => Side.both (p i).x) (fun i => ⟨(A i).source (B i),1⟩) z m (n.add n)
    (Paired.all _ _ m h.sources) (Paired.all _ _ (n.add n) h.images) hz

theorem early (z : ∀ i, Answer ((A i).Pairs (B i)))
    (hz : Word Γ (fun i => QuarticJoined.reply ((A i).pairNumbered (B i)) (z i))) :
    Word Γ (fun i => Pullback.reply (Side.ambient (p i).x).action ((A i).recover (B i) (z i))) :=
  h.pull _ (Paired.project (fun i => square (p i)) (fun i => (A i).forget (B i))
    (fun i => ((A i).pairNumbered (B i)).action) z (fun _ => rfl) hz)

theorem late (z : ∀ i, Answer ((A i).Product (B i)))
    (hz : Word Γ (fun i => QuarticJoined.reply ((A i).covers (B i)) (z i))) :
    Word Γ (fun i => Pullback.reply (Side.ambient (p i).x).action
      ((A i).returnPairs (B i) (z i))) :=
  h.pull _ (Paired.project (fun i => square (p i)) (fun i => (A i).projectPair (B i))
    (fun i => ((A i).covers (B i)).action) z (fun _ => rfl) hz)

end Basis

end Bilateral
end GI.LogSquared.Wide.Wire
end

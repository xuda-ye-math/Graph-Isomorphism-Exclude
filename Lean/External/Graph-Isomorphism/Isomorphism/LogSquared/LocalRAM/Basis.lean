module

public import Isomorphism.LogSquared.LocalRAM.ShortMoves
public import Isomorphism.LogSquared.LocalRAM.LongMoves
public import Isomorphism.First.Quartic.Diagonal.Square

@[expose] public section

/-!
# Reading both columns in the original carrier

The same ordered generators are used twice. The ambient columns
retain the kernel that could be lost by looking only at the action
on the top and the marks.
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

structure Basis (Γ : Context α) (p : α → Panel) (A B : ∀ i, (p i).x.Side) : Prop where
  panel : Panel.Known Γ p
  first : PermList Γ (fun i => (A i).generators.map (p i).u)
  second : PermList Γ (fun i => (B i).generators.map (p i).u)

abbrev square (p : Panel) := Wreath.square (Side.joint p.x)

namespace Basis

variable (h : Basis Γ p A B)
include h

theorem reindex {β : Type} (f : β → α) :
    Basis (Γ.reindex f) (fun i => p (f i)) (fun i => A (f i)) (fun i => B (f i)) :=
  ⟨h.panel.reindex f,h.first.reindex f,h.second.reindex f⟩

theorem left : Panel.Known Γ (fun i => (p i).side (A i)) := h.panel.side A h.first

theorem right : Panel.Known Γ (fun i => (p i).side (B i)) := h.panel.side B h.second

theorem sources : PermList Γ (fun i => ((A i).source (B i)).map (Side.ambient (p i).x).action) :=
  Diagonal.product (fun i => (p i).u) h.panel.degree
    (fun i => (A i).generators) (fun i => (B i).generators) h.first h.second

theorem images : PermList Γ (fun i =>
    ((A i).source (B i)).map ((square (p i)).comp (Side.both (p i).x))) :=
  Diagonal.product (fun i => (p i).joint) (h.panel.topDegree.add h.panel.marks)
    (fun i => (A i).generators) (fun i => (B i).generators)
    (h.panel.joint _ h.first) (h.panel.joint _ h.second)

end Basis

end Bilateral
end GI.LogSquared.Wide.Wire
end

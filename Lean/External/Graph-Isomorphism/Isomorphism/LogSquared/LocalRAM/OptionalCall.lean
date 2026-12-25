module

public import Isomorphism.LogSquared.LocalRAM.Moves

@[expose] public section

/-! # The empty state issues no call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First.Image

variable {α : Type} {Γ : Formula.Context α} {A I : α → Type}
    {z : ∀ i, Option (A i)} {g : ∀ i, A i → I i} {t : ∀ i, I i → Script}
    {u : ∀ i, Option (A i) → Bits} {p : ∀ i, I i → Option (A i)}

theorem optional_call (test : Num Γ (fun i => bit (z i = none)))
    (empty : Word Γ (fun i => u i none))
    (act : ∀ {β : Type} (f : β → α) (a : ∀ i, A (f i)), (∀ i, z (f i) = some (a i)) →
      Plays (Γ.reindex f) (fun i => t (f i) (g (f i) (a i)))
        (fun i => u (f i) (p (f i) (g (f i) (a i))))) :
    Plays Γ (fun i => ((z i).map (g i)).toList.flatMap (t i))
      (fun i => u i ((z i).bind fun a => p i (g i a))) := by
  refine Plays.option test ?_ ?_
  · intro β f h
    refine Plays.congr (Plays.done (empty.reindex f)) ?_ ?_
    · intro i
      simp [h i]
    · intro i
      simp [h i]
  · intro β f a h
    refine Plays.congr (act f a h) ?_ ?_
    · intro i
      simp [h i]
    · intro i
      simp [h i]

end Bilateral
end GI.LogSquared.Wide.Wire
end

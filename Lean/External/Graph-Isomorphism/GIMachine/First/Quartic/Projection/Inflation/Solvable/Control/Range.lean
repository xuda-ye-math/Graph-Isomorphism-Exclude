module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Control.Code

@[expose] public section

/-!
# Compiling parametrized stack rules

The witness of a rule may contain a type. Only families over the
small input context enter a word formula.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control

open Derivation Formula

theorem runs_of_range {T : Type 1} (f : T → Rule)
    (down : ∀ {α : Type} {Γ : Context α} (x : α → T),
      Word Γ (fun a => (f (x a)).input) → Word Γ (fun a => (f (x a)).command))
    (up : ∀ {α : Type} {Γ : Context α} (x : α → T) (l : α → Link),
      (∀ a, (f (x a)).call = some (l a)) → Word Γ (fun a => (f (x a)).input) →
      Word Γ (fun a => (l a).response) → Word Γ (fun a => (l a).resume)) :
    Runs (accepts f) := by
  constructor
  · intro α Γ x h hw
    choose y hy using h
    exact (down y (hw.congr fun a => congrArg Rule.input (hy a).symm)).congr
      fun a => congrArg Rule.command (hy a)
  · intro α Γ x l h he hw
    choose y hy using h
    exact up y l (fun a => (congrArg Rule.call (hy a)).trans (he a))
      (hw.congr fun a => congrArg Rule.input (hy a).symm)

end GI.RAM.First.Quartic.Inflation.Solvable.Control

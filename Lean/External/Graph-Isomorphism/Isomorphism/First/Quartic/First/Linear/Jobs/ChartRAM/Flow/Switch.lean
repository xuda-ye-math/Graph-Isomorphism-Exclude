module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Replies
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-!
# Branching on a filtered coset

A negative tag ends the computation with no further calls. A
positive tag exposes the rest of the word to the next stage.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Replies

variable {α : Type} {Γ : Context α} {m : α → ℕ} {G : α → Type}
    [∀ i, Group (G i)] (u : ∀ i, G i →* Perm (m i))
    (z : ∀ i, Option (GeneratorCoset (G i)))
    (hz : Word Γ (fun i => reply (u i) (z i)))

include hz

theorem switch (l : ∀ i, Option (GeneratorCoset (G i)) → Script)
    (v : ∀ i, Option (GeneratorCoset (G i)) → Bits)
    (stop : ∀ i, l i none = [] ∧ v i none = [false])
    (step : ∀ {β : Type} (e : β → α) (a : ∀ i, GeneratorCoset (G (e i))),
      Word (Γ.reindex e) (fun i => coset (u (e i)) (a i)) →
      Plays (Γ.reindex e) (fun i => l (e i) (some (a i))) (fun i => v (e i) (some (a i)))) :
    Plays Γ (fun i => l i (z i)) (fun i => v i (z i)) := by
  have hb := emptyBit (fun i => reply (u i)) hz (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option hb
  · intro β e h
    exact (Plays.done (Word.bit _ false)).congr
      (fun i => ((congrArg (l (e i)) (h i)).trans (stop (e i)).1).symm)
      (fun i => ((congrArg (v (e i)) (h i)).trans (stop (e i)).2).symm)
  intro β e a h
  have ha : Word (Γ.reindex e) (fun i => coset (u (e i)) (a i)) := by
    apply ((hz.reindex e).drop (Num.const _ 1)).congr
    intro i
    rw [Function.comp_apply,h i]
    rfl
  exact (step e a ha).congr (fun i => congrArg _ (h i).symm)
    (fun i => congrArg _ (h i).symm)

end Replies
end GI.Quartic.Large.Linear.Jobs.ChartRAM

module

public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# Branching on an optional answer

Treat the absence of a coset separately from a pending request.
The choice on a nonempty answer is a proof-side name for the word
previously computed by the controller.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.First.Image

variable {α : Type} {Γ : Formula.Context α} {l : α → Script} {u : α → Bits}
  {A : α → Type} {z : ∀ i, Option (A i)}

theorem emptyBit (code : ∀ i, Option (A i) → Bits) (h : Word Γ (fun i => code i (z i)))
    (zero : ∀ i, code i none = [false])
    (present : ∀ i a, (code i (some a)).headD false = true) :
    Num Γ (fun i => bit (z i = none)) := by
  apply (h.iteTop (Word.const _ []) (Word.bit _ true)).length.congr
  intro i
  cases z i with
  | none => rw [zero,bit_true rfl]; rfl
  | some a => rw [present,bit_false (Option.some_ne_none _)]; rfl

theorem Plays.option (h : Num Γ (fun i => bit (z i = none)))
    (zero : ∀ {β : Type} (f : β → α), (∀ i, z (f i) = none) →
      Plays (Γ.reindex f) (fun i => l (f i)) (fun i => u (f i)))
    (present : ∀ {β : Type} (f : β → α) (a : ∀ i, A (f i)), (∀ i, z (f i) = some (a i)) →
      Plays (Γ.reindex f) (fun i => l (f i)) (fun i => u (f i))) :
    Plays Γ l u := by
  apply Plays.cases h
  · exact zero _ (fun i => i.property)
  · let f := @Subtype.val α (fun i => z i ≠ none)
    have hv : ∀ i, ∃ y, z (f i) = some y := by
      intro i
      cases he : z (f i) with
      | none => exact (i.property he).elim
      | some a => exact ⟨a,rfl⟩
    choose y he using hv
    intro δ g w v b issued tape
    exact present f y he g issued tape

theorem Plays.ifTest {P : α → Prop} (hp : Num Γ (fun i => bit (P i)))
    (yes : ∀ {β : Type} (f : β → α), (∀ i, P (f i)) →
      Plays (Γ.reindex f) (fun i => l (f i)) (fun i => u (f i)))
    (no : ∀ {β : Type} (f : β → α), (∀ i, ¬ P (f i)) →
      Plays (Γ.reindex f) (fun i => l (f i)) (fun i => u (f i))) :
    Plays Γ l u :=
  Plays.cases hp (yes _ (fun i => i.property)) (no _ (fun i => i.property))

end GI.Quartic.OrdinaryRAM.Regular.Layers

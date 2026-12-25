module

public import Isomorphism.LogSquared.LocalRAM.Policy

@[expose] public section

/-!
# Services used in the late stage

Only the encoded child and root measure are needed for an upper
call. The affine player starts with a valid short pair list and
the two computed generator lists for the abelian section.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

open GI.Faithful
open GI.LogSquared.Affine.Raw (Item pairs Replies)

structure UpperPlayer (Γ : Formula.Context α) (B : α → Policy) : Prop where
  direct : ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ (x : β → StageInput) (r : ∀ i, (x i).j.Reply) (s : β → Script),
      Num Δ (fun i => (x i).m) → Word Δ (fun i => visiblePacket (x i).F.direct) →
      (∀ i, (B (g i)).upper (x i) .upper (r i) (s i)) →
      Plays Δ s (fun i => (x i).j.encodeReply (r i))
  paired : ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ (x : β → StageInput) (w : ∀ i, (x i).Pair) (z : ∀ i, (x i).Twin true (w i))
      (r : ∀ i, ((x i).Second true (w i) (z i)).Reply) (s : β → Script),
      Num Δ (fun i => (x i).m) →
      Word Δ (fun i => visiblePacket ((x i).F.paired (((x i).stage true).pack (w i) (z i)))) →
      (∀ i, (B (g i)).upper (x i) (.paired (w i) (z i)) (r i) (s i)) →
      Plays Δ s (fun i => ((x i).Second true (w i) (z i)).encodeReply (r i))

def AffinePlayer (Γ : Formula.Context α) (B : α → Policy) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ {x : β → StageInput}, Screen Δ x →
    (∀ i, ∃ a s, (B (g i)).upper (x i) .upper a s) →
    Word Δ (fun i => ((x i).F.partSlice (some false)).generatorBits) →
    Word Δ (fun i => (x i).F.leftover.generatorBits) →
    ∀ (a : ∀ i, (x i).sample.t.Pairs) (f : ∀ i, Replies (x i).F (x i).hd)
      (s : ∀ i, Item (x i).F (x i).hd → Script),
      Word Δ (fun i => (x i).sample.pairs (a i)) →
      (∀ i, (x i).sample.t.Valid (x i).F.leftover (a i)) →
      (∀ i, (x i).sample.t.ShortList (a i)) →
      (∀ i, ∀ q ∈ (pairs (x i).F (x i).hd (a i)).requests (f i),
        q.Good (f i q) ∧ (B (g i)).affine (x i) q (f i q) (s i q)) →
      Plays Δ (fun i => ((pairs (x i).F (x i).hd (a i)).requests (f i)).flatMap (s i))
        (fun i => (x i).sample.pairs ((pairs (x i).F (x i).hd (a i)).run (f i)))

end GI.LogSquared.Feedback.Pass
end

module

public import Isomorphism.LogSquared.LocalRAM.RowTrace

@[expose] public section

/-!
# A bit implementation of a single issued projection

The caller supplies the current word. Only a present coset can
request an exit. Its answer is pulled back into the same encoding.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First.Image
variable {α : Type} {Γ : Formula.Context α} {A I Y : α → Type}
    {D : ∀ i, Plan (A i) (I i) (Y i)}
    {code : ∀ i, Option (A i) → Bits} {final : ∀ i, Y i → Bits}

def Move (Γ : Formula.Context α) (D : ∀ i, Plan (A i) (I i) (Y i))
    (code : ∀ i, Option (A i) → Bits) (g : ∀ i, A i → I i) : Prop :=
  ∀ {β : Type} (f : β → α) (a : ∀ i, A (f i)),
    Word (Γ.reindex f) (fun i => code (f i) (some (a i))) →
    ∀ (r : ∀ i, ((D (f i)).target (g (f i) (a i))).j.Reply) (s : β → Script),
      (∀ i, Exit.Matches ((D (f i)).target (g (f i) (a i))) (r i) (s i)) →
      Plays (Γ.reindex f) s (fun i => code (f i) ((D (f i)).pull (g (f i) (a i)) (r i)))

structure Controller (Γ : Formula.Context α) (D : ∀ i, Plan (A i) (I i) (Y i))
    (code : ∀ i, Option (A i) → Bits) (final : ∀ i, Y i → Bits) : Prop where
  empty : ∀ i, code i none = [false]
  someBit : ∀ i a, (code i (some a)).headD false = true
  left : Move Γ D code (fun i => (D i).first)
  right : Move Γ D code (fun i => (D i).second)
  finish : ∀ {β : Type} (f : β → α) (a : ∀ i, Option (A (f i))),
    Word (Γ.reindex f) (fun i => code (f i) (a i)) →
    Word (Γ.reindex f) (fun i => final (f i) ((D (f i)).out (a i)))

end Bilateral
end GI.LogSquared.Wide.Wire
end

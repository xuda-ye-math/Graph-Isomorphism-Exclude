module

public import Isomorphism.LogSquared.LocalRAM.OptionalCall

@[expose] public section

/-! # Replaying one projection on the reached cosets -/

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

variable (h : Controller Γ D code final) (z : ∀ i, Option (A i))
    (r : ∀ i, (D i).Replies) (t : ∀ i, I i → Script)

include h

theorem Controller.one {g : ∀ i, A i → I i} (move : Move Γ D code g)
    (ok : ∀ i, ∀ q ∈ ((z i).map (g i)).toList, Exit.Matches ((D i).target q) (r i q) (t i q))
    {β : Type} (f : β → α) (hz : Word (Γ.reindex f) (fun i => code (f i) (z (f i)))) :
    Plays (Γ.reindex f) (fun i => ((z (f i)).map (g (f i))).toList.flatMap (t (f i)))
      (fun i => code (f i) ((D (f i)).step (r (f i)) (g (f i)) (z (f i)))) := by
  have test := emptyBit (fun i => code (f i)) (z := fun i => z (f i)) hz
    (fun i => h.empty (f i)) (fun i => h.someBit (f i))
  refine optional_call (g := fun i => g (f i)) (t := fun i => t (f i))
    (u := fun i => code (f i)) (p := fun i q => (D (f i)).pull q (r (f i) q))
    test ((Word.const _ [false]).congr (fun i => (h.empty (f i)).symm)) ?_
  intro γ k a ha
  refine move (f ∘ k) a ((hz.reindex k).congr (fun i => congrArg (code (f (k i))) (ha i)))
    (fun i => r (f (k i)) (g (f (k i)) (a i))) _ ?_
  intro i
  apply ok
  simp [ha i]

end Bilateral
end GI.LogSquared.Wide.Wire
end

module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Handles

@[expose] public section

/-!
# Conditional replay

Split the current context by one visible predicate. Each side sees
the same ordered request prefix, restricted to its own inputs.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion Adaptive

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D}
    {α : Type} {Γ : Context α} {x : α → Node B read}
    {s t : ∀ i, (x i).Instruction D.Normal c}

theorem congr (h : HandlesInstruction E Γ x s) (e : ∀ i, s i = t i) :
    HandlesInstruction E Γ x t := funext e ▸ h

theorem branch (p : α → Prop) (hp : Num Γ (fun i => bit (p i)))
    (yes : HandlesInstruction E (Γ.reindex (@Subtype.val α p))
      (fun i => x i.val) (fun i => s i.val))
    (no : HandlesInstruction E (Γ.reindex (@Subtype.val α fun i => ¬ p i))
      (fun i => x i.val) (fun i => s i.val)) :
    HandlesInstruction E Γ x s := by
  intro seen todo cut log
  apply cases_word (P := p) hp
  · let e := @Subtype.val α p
    exact yes (seen ∘ e) (todo ∘ e) (fun i => cut (e i)) (log.reindex e)
  · let e := @Subtype.val α fun i => ¬ p i
    exact no (seen ∘ e) (todo ∘ e) (fun i => cut (e i)) (log.reindex e)

end GI.RAM.Auxiliary.SingleExponential.Components

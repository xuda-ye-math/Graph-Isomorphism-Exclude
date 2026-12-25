module

public import GIMachine.Quartic.Affine.Advance.Code

@[expose] public section

/-!
# Moving a packing into a loop context
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {K : ∀ a, (M a).NormalNode} {a R : α → ℕ}
    {β : Type} {Δ : Context β}

namespace Covered

variable {C : ∀ i, (M i).LetterCover} (h : Covered Γ u C)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Covered Δ (M := fun b => M (e b)) (fun b => u (e b)) (fun b => C (e b)) where
  count := h.count.pull e r hr
  colors := h.colors.pull e r hr
  color := h.color.pull e r hr
  gens := Word.pull h.gens e r hr
  letters := Word.pull h.letters e r hr

theorem liftFin (n : α → ℕ) :
    Covered (Γ.bindFin n) (M := fun z => M z.1) (fun z => u z.1) (fun z => C z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Covered

namespace Packed

variable {B : ∀ i, (M i).Packing (K i) (a i) (R i)} (h : Packed Γ u B)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Packed Δ (M := fun b => M (e b)) (fun b => u (e b)) (fun b => B (e b)) where
  size := h.size.pull e r hr
  maps := Word.pull h.maps e r hr
  cover := h.cover.pull e r hr

theorem liftFin (n : α → ℕ) :
    Packed (Γ.bindFin n) (M := fun z => M z.1) (fun z => u z.1) (fun z => B z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Packed

namespace Advanced

variable [∀ a, DecidableEq (P a)]
    {A : ∀ i, (M i).Advance (K i) (a i) (R i)} (h : Advanced Γ u A)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Advanced Δ (M := fun b => M (e b)) (fun b => u (e b)) (fun b => A (e b)) where
  next := Word.pull h.next e r hr
  size := h.size.pull e r hr
  maps := Word.pull h.maps e r hr
  cover := h.cover.pull e r hr

theorem liftFin (n : α → ℕ) :
    Advanced (Γ.bindFin n) (M := fun z => M z.1) (fun z => u z.1) (fun z => A z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Advanced

end GI.RAM.First.Quartic.Inflation.Affine.Principal

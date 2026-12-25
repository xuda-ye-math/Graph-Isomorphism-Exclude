module

public import Isomorphism.LogSquared.WideRAM.Driver
public import Isomorphism.LogSquared.Feedback.Compose
public import Isomorphism.LogSquared.WideRAM.Gate

@[expose] public section

/-!
# Reading the ordinary traversal from the two headers

An occurrence contributes one pair even if the child invokes two
programs. The two inner traces stay inside the child.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace WholeJob

variable (A : Family c w) (P : Projections c w) (f : Responses) (e : ℕ) (x : WholeJob)

def exchange (z : x.Ask c w) := [x.pair P f e z]

theorem ready (h : ∀ {β : Type} {Δ : Context β} (y : β → WholeJob),
    Num Δ (fun i => (Scales.mk (y i).d).P) → Num Δ (fun i => (y i).d) →
    Word Δ (fun i => (y i).j.payload.encode) →
    Plays Δ (fun i => events ((y i).script A) ((y i).responses P f e)
      ((y i).exchange P f e)) (fun i => (y i).final A P f e)) :
    Visible A P f e := by
  intro β Δ z hz hw
  choose y hy using hz
  have eq : z = fun i => (y i).deck A P f e := funext fun i => (hy i).symm
  subst z
  unfold Deck.input expanded header at hw
  obtain ⟨hp,body⟩ := Labels.readNat hw
  obtain ⟨hd,packet⟩ := Labels.readNat body
  have play := h y hp hd packet
  exact play.congr (fun i => events_singleton _ _ ((y i).pair P f e)) (fun _ => rfl)

end WholeJob

end GI.LogSquared.Wide.Wire
end

module

public import Isomorphism.LogSquared.FrameRAM.DescentRank
public import Isomorphism.LogSquared.FrameRAM.ProfileRestriction
public import Isomorphism.LogSquared.FrameRAM.MarkRestrict
public import Isomorphism.LogSquared.FrameRAM.ImageRestrict

@[expose] public section

/-! # Lower rank is independent of the choice of the running transporter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential Support
variable {a : α → Node}

def Below (Γ : Formula.Context α) (a : α → Node) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ u : β → Node, (∀ i, (a (e i)).profile.Deletes (u i).profile) →
      (∀ i, (u i).v.P.rank < (a (e i)).v.P.rank) →
      Equipped Δ u → Solved Δ u

theorem Below.pull (h : Below Γ a) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Below Δ (a ∘ e) := by
  intro γ Ω f j
  exact h (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

theorem Below.current (h : Below Γ a) (c : ∀ i, GeneratorCoset (a i).H) :
    Below Γ (fun i => (a i).current (c i)) := by
  intro β Δ e inc u cut
  exact h inc u (fun i => ((a (e i)).currentProfile (c (e i))).before (cut i))

end Node

end GI.LogSquared.FrameRAM
end

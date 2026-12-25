module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualPaid

@[expose] public section

/-! # Exact transporter answers with a common payment convention -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
variable {c : α → Control} {w : α → ℕ} {f : α → Policy} {m n : α → ℕ}
  {G : α → Type} [∀ i, Group (G i)] {p : ∀ i, G i →* Perm (n i)}
  {A : ∀ i, Set (G i)}

abbrev Response (Γ : Formula.Context α) (c : α → Control) (w : α → ℕ) (f : α → Policy)
    (m : α → ℕ) {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (p : ∀ i, G i →* Perm (n i)) (A : ∀ i, Set (G i)) :=
  Paid Γ c w f m (Y := fun i => {z : Option (GeneratorCoset (G i)) // answers z = A i})
    (fun i z => Solvable.reply (p i) z.val)

theorem Response.change {B : ∀ i, Set (G i)} (h : Response Γ c w f m p A)
    (e : ∀ i, A i = B i) : Response Γ c w f m p B :=
  Eq.mp (congrArg (Response Γ c w f m p) (funext e)) h

theorem Response.free (z : ∀ i, Option (GeneratorCoset (G i)))
    (hz : Word Γ (fun i => Solvable.reply (p i) (z i))) (he : ∀ i, answers (z i) = A i) :
    Response Γ c w f m p A :=
  Paid.done (fun i => ⟨z i,he i⟩) hz
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end

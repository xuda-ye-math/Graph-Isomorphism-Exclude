module

public import Isomorphism.SingleExponential.Chief.Render.Membership

@[expose] public section

/-!
# Comparing cosets of the installed subgroup
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open GI.Position.Batches GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

attribute [local irreducible] Frame.Chief.letterCount

theorem Shown.subgroupMatches (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val)) :
    Seed.Matches Γ (fun i => cosets ((z i).atom (r i)).shortDisplay.K)
      (fun _ => QuotientGroup.mk 1) (fun i => (z i).rowAct (r i)) :=
  (w.parsed r hr).matchesCosets

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

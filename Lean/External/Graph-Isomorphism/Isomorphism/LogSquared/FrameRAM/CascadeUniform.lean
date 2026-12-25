module

public import Isomorphism.LogSquared.FrameRAM.CascadeReturn
public import Isomorphism.LogSquared.FrameRAM.CascadeInstall

@[expose] public section

/-! # One compiled traversal for panels of arbitrary input rank -/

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
open GI.Service Support
variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} {f : α → Policy}

theorem step (main : CFSG) : Step := by
  intro α Γ r a j p ends u f
  have b : Entry Γ a (orders j) := u.localBase.entry
  change Yield Γ f (Y := fun _ => Bits) (fun _ y => y)
    (fun i w s => Correct (r i) (a i) s w)
  apply branch (b.toWeights.stop b.cutoff)
  · let e := @Subtype.val α (fun i => (a i).v.active ≤ (a i).z.M)
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact smallReturn (ends.pull inc) (u.pull inc) (f ∘ e) (fun i => i.property)
  let e := @Subtype.val α (fun i => ¬(a i).v.active ≤ (a i).z.M)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact largeReturn main (ends.pull inc) (u.pull inc) (f ∘ e) (fun i => Nat.lt_of_not_ge i.property)

/-- No fixed rank, algebra list, or family of child solvers occurs in the
program parameter. A readable allowance and the boundary services suffice. -/
theorem uniform (main : CFSG) : Traversal := by
  intro α Γ Q ends v ok data scale lease
  exact traversal (step main) ends v ok data scale lease
end Cascade

end Node

end GI.LogSquared.FrameRAM
end

module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankWithin

@[expose] public section

/-! # Only the strict continuation is needed at a boundary of the first frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

attribute [local instance] Node.restrict GI.LogSquared.FrameRAM.Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

/-- Existence of a mathematical product change supplies no program for it.
The continuation must work from the readable input and inherited context. -/
def Boundary (Γ : Formula.Context α) (q : α → Query) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ v : β → GI.LogSquared.FrameRAM.Node,
    (∀ i, (q (e i)).within (v i).profile) → Node.Equipped Δ v →
    (∀ i, 0 < (v i).v.d) → (∀ i, (v i).z.M < (v i).v.active) →
    (∀ i, (v i).StrictInput) →
    (∀ i, ∃ a : (v i).profile.Record (q (e i)).radius (q (e i)).family.widthSum
      ((q (e i)).radius*(q (e i)).family.widthSum), Nonempty ((v i).Turn a)) →
    Node.Solved Δ v

theorem boundaryEnds (h : Boundary Γ q) : Node.Ends Γ (fun i => (q i).within) := by
  refine ⟨fun _ _ _ => within_restrict,fun _ _ _ => within_delete,?_,?_⟩
  · intro β Δ e inc v ok hv pos small
    exact Node.solvableLeaf (Γ := Δ) (a := v) (fun i => (ok i).2.2.1)
      (e := id) (Δ := Δ) ⟨id,fun _ _ => rfl⟩ hv pos small
  intro β Δ e inc v ok hv pos large gap
  exact h inc v ok hv pos large gap (fun i => within_turn (ok i) (gap i))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

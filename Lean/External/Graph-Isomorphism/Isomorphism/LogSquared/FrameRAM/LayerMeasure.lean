module

public import Isomorphism.LogSquared.FrameRAM.StackMeasure
public import Isomorphism.LogSquared.FrameRAM.AffineZero

@[expose] public section

/-! # Count the affine call exactly when a slice succeeds with positive height -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue
variable {N : Subgroup G} [N.Normal] [Finite A]

namespace Record
variable [Finite G] {b : ℕ} (z : Record M N b)

variable (v : Stacks.Host G)
open FrameTree.Levels

variable (y : Stack.Reply (labels (M := M)))

def differenceCalls : List Node :=
  match he : y.answer with
  | none => []
  | some c =>
    if Sections.Presentation.fee M = 0 then []
    else [(z.d.affineJob c (Data.match_of_some c y he) v).node]

omit [Finite A] in
theorem difference_eq :
    let ds := (z.differenceCalls v y).map (fun a => a.v.d)
    ds = [] ∨ (0 < Sections.Presentation.fee M ∧ ds = [Sections.Presentation.fee M + 1]) := by
  dsimp only [differenceCalls]
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · next h =>
    refine Or.inr ⟨Nat.pos_of_ne_zero h,?_⟩
    exact congrArg (fun n : ℕ => [n]) (z.d.affine_size _ _ v)

def visits := z.stackCalls v ++ z.differenceCalls v y

theorem visit_price :
    let ds := (z.visits v y).map (fun a => a.v.d)
    squares ds ≤ (b+4) * M.width^2 ∧ ∀ n ∈ ds, n ≤ M.room := by
  dsimp only [visits]
  rw [List.map_append,z.stack_eq]
  exact z.showGrade.measured (z.difference_eq v y)

end Record
end Bands

end GI.LogSquared.FrameRAM
end

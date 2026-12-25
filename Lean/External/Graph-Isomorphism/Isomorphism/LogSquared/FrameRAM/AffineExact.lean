module

public import Isomorphism.LogSquared.FrameRAM.AffineJob

@[expose] public section

/-! # Exact solutions after restricting to the slice stabilizer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M)


variable (c : GeneratorCoset G) (hc : matched M c)


variable [Finite G] (u : Stacks.Host G)

abbrev smaller := Tail.smaller c M.action.spaces M.left M.right

omit [Finite G] in
theorem task_smaller :
    (lifts c hc).task start (goal c hc) = smaller (M := M) c :=
  (M.action.restrict (Tail.group c)).question_exact (factor M)
    (M.action.source_fixed c hc) (M.action.stable_restrict _ M.stable)
    (X := M.left) ⟨M.aligned,rfl⟩ (M.action.aligned M.stable c hc M.aligned')

theorem affine_exact :
    (d.affineJob c hc u).node.solutions = smaller (M := M) c :=
  ((lifts c hc).child_exact start (goal c hc)).trans (task_smaller c hc)

omit [Finite G] in
include d hc in
theorem all_at_zero (h : Sections.height (ZMod p) (factor M) = 0) :
    smaller (M := M) c = Set.univ := by
  let _ : Module.Finite (ZMod p) (Delta M) := Module.Finite.of_basis d.deltaBasis
  exact (task_smaller c hc).symm.trans ((lifts c hc).zero_task start (goal c hc) h)

def restore (r : Stack.Reply (smaller (M := M) c)) : Stack.Reply M.labels :=
  Tail.restore c M.action.spaces M.left M.right (M.action.required M.stable c hc) r

end Data
end Bands

end GI.LogSquared.FrameRAM
end

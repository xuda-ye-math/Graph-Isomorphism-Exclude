module

public import Isomorphism.LogSquared.FrameRAM.AffineExact
public import Isomorphism.LogSquared.FrameRAM.ShelfSlice

@[expose] public section

/-! # Failure and zero height need no further recursive call -/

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


include d hc in
theorem flat (h : Sections.height (ZMod p) (factor M) = 0) :
    c.solutions = M.labels := by
  have e := Tail.restore_set c M.action.spaces M.left M.right
    (M.action.required M.stable c hc)
  refine Set.Subset.antisymm (fun g hg => ?_) (M.action.required M.stable c hc)
  rw [← show _ = M.labels from e]
  refine ⟨⟨g*c.rep⁻¹,hg⟩,?_,inv_mul_cancel_right _ _⟩
  rw [show Tail.smaller c M.action.spaces M.left M.right = Set.univ from
    d.all_at_zero c hc h]
  trivial

variable (r : Stack.Reply (Record.labels (M := M)))

theorem match_of_some (he : r.answer = some c) : matched M c := by
  have t := M.action.read_slice M.stable M.aligned M.aligned' M.killed r
  rw [he] at t
  exact t

def failed (he : r.answer = none) : Stack.Reply M.labels :=
  ⟨none,M.action.stop M.stable M.aligned M.aligned' M.killed r he,fun _ h => by contradiction⟩

def level (he : r.answer = some c) (h : Sections.height (ZMod p) (factor M) = 0) :
    Stack.Reply M.labels :=
  ⟨some c,d.flat c (match_of_some c r he) h,he ▸ r.short⟩

end Data
end Bands

end GI.LogSquared.FrameRAM
end

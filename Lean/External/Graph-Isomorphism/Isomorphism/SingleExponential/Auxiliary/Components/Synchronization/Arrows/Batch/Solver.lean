module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Replay

@[expose] public section

/-!
# The ordinary batch for a failed large level

A single retained batch covers all parent movements. Each archived reply
is translated once, and the resulting complete table is solved on the same
letters before returning to the frame.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open Double.Site Double.Site.Prepared

variable {c : ℕ}

/-- Solve a failed relaxed comparison by its field-fixing branch table. -/
def thinFailed (k : Arrows.BranchProgram) (hc : 32 ≤ c) : ThinFailed c :=
  fun _ a _ _ A _ b hs B =>
    .task ((Arrows.Branches.schedule a.q A B k hc b hs).task a
      (Arrows.Branches.finish a.q A B))

theorem thinFailed_renders (k : Arrows.BranchProgram) (hk : k.Renders) (hc : 32 ≤ c) :
    ThinFailed.Renders (thinFailed k hc) := by
  intro α Γ w d f a h r A lin b hs B v u D child P V
  let q := fun i => (a i).q
  let s := fun i => Arrows.Branches.schedule (q i) (A i) (B i) k hc (b i) (hs i)
  let finish := fun i => Arrows.Branches.finish (q i) (A i) (B i)
  have budget : Num Γ (fun i => 2 ^ Fintype.card (w i).j.X) := v.frame.budget
  have inputs := Arrows.Branches.inputs q A B D budget V P k hk hc b hs
  refine Reduction.Delivered.task (fun i => (s i).task (a i) (finish i)) (fun _ => rfl) ?_
  apply Arrows.Direct.handles a s finish v inputs
  intro β e out log
  exact Arrows.Branches.finishWord (fun i => q (e i)) (fun i => A (e i)) (fun i => B (e i))
    (D.weaken (e := e) ⟨id,fun _ _ => rfl⟩) (budget.reindex e)
    k hc (fun i => b (e i)) (fun i => hs (e i)) out log (Word.reindex u.known.labels e)

end GI.RAM.Auxiliary.SingleExponential.Components.Part

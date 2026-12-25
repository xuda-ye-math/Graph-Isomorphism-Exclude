module

public import Isomorphism.LogSquared.LinkRAM.Services
public import Isomorphism.LogSquared.Top.Small

@[expose] public section

/-! # At exponent zero every issued leaf has already failed the two-point test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CompactPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build (cover wire view)
open GI.Vector.Affine (Principal)
open GI.LogSquared.Feedback

open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open Job.Link
variable {d : α → ℕ} {A : Job.Link.Solver 0} {R : α → Job.Link.Residual 0}
    {extra : α → Bits}

/-- This is specific to raw leaves of the cut recursion. The previous
    probe solves every module with at most one bit, before issuing a leaf. -/
theorem not_small (c : Job.Link.Leaf d A R) : ¬ c.fits 0 :=
  fun h => c.q.wide.not_ge h

theorem no_compact : Job.Link.Compact d A R extra := by
  intro β Δ c _ hs
  apply (Word.const Δ []).congr
  intro i
  exact (not_small (c i) (hs i)).elim

theorem programs
    (top : RawPlay.Projected (Job.Link.family d A R) extra 0)
    (lin : RawPlay.Linear (Job.Link.family d A R) extra 0)
    (perf : RawPlay.Perfect (Job.Link.family d A R) extra 0) :
    Job.Link.Programs d A R extra :=
  ⟨no_compact,top,lin,perf⟩

end GI.LogSquared.Wide.Wire.CompactPlay
end

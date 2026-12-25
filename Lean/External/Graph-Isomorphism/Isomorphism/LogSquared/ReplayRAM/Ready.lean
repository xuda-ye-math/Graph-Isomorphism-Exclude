module

public import Isomorphism.LogSquared.ReplayRAM.Visible

@[expose] public section

/-! # Reduce graph recovery to the large structural traversal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace ProgramPath

variable {A : Source} {k : ℕ} {B : ProgramPath A}

def Counted (B : ProgramPath A) : Prop :=
  ∃ a b, ∀ v h, (B.steps v h).length ≤ LogSquaredBudget a b v.size v.d

theorem count (hc : B.Counted) : Routing.Local.Counted B.route := by
  obtain ⟨a,b,h⟩ := hc
  refine ⟨a,b,fun v => ?_⟩
  change (B.path v).length ≤ _
  unfold path
  split
  · rw [List.length_map]
    exact h _ _
  · exact LogSquaredBudget.positive _ _ _ _

theorem installed (T : B.Tools k) {p : Program}
    (leaf : LogSquaredWindow.Implements (k+2+64) A.base p)
    (play : B.Large) (hc : B.Counted) : A.fixed.Implemented k := by
  obtain ⟨L⟩ := T.install leaf
  exact Routing.implement L (visible play) (count hc)

theorem graph (main : GI.CFSG.Factors) (T : B.Tools 41) {p : Program}
    (leaf : LogSquaredWindow.Implements 107 A.base p)
    (play : B.Large) (hc : B.Counted) :
    ∃ g a b, FullBound g a b ∧ LogSquared.Measured g a b :=
  A.fixed.joint main (installed T leaf play hc)
end ProgramPath

end GI.LogSquared.Replay
end

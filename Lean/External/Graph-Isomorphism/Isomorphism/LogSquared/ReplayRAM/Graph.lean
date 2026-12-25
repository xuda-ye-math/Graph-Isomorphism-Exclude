module

public import Isomorphism.LogSquared.ReplayRAM.Port
public import Isomorphism.LogSquared.GraphRAM.Clean

@[expose] public section

/-! # Reduce the graph theorem to uniform charged local turns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Source

variable (A : Source) {k : ℕ}

/-- The dispatch and return routines see just the displayed words. -/
def Implemented (k : ℕ) : Prop :=
  ∃ E : Engine A.actual k, Paid Visit.size Visit.d (fun v => E.fee (A.deck v))

theorem joint (main : GI.CFSG.Factors) (h : A.Implemented 41) :
    ∃ p a b, FullBound p a b ∧ LogSquared.Measured p a b := by
  obtain ⟨E,paid⟩ := h
  obtain ⟨port⟩ := A.port E paid
  exact GraphRAM.joint main port A.correct
end Source

end GI.LogSquared.Replay
end

module

public import Isomorphism.LogSquared.GraphRAM.Screens
public import Isomorphism.LogSquared.PayloadRAM.Accepted
public import GIMachine.Window.LogSquared.Cyclic

@[expose] public section

/-! # Installing the simultaneous graph and explicit-action programs

The few rates not prescribed by the short-string service may be fixed once
and for all. They do not depend on the inputs or on the degree bound.
-/

set_option autoImplicit false

namespace GI.LogSquared.Wide.Wire.LinearPlay
open GI.RAM GI.Faithful.Window GI.LogSquared.Models GI.Bound
open GI.LogSquared.Wide.Wire.Payload

theorem graph_and_child (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts)
    {R : Lang.Program} {s : ℕ} (win : HJ.Strings R s) (render : RecoveryPlay.Renders) :
    (∃ p u v, FullBound p u v ∧ LogSquared.Measured p u v) ∧ Nonempty (Explicit.Wire.Service 39) := by
  obtain ⟨B,_,_⟩ := GI.RAM.LogSquaredWindow.cyclic win
    ⟨0,1,2,by decide,by decide,by decide⟩
  let t : Monomial := ⟨0,1⟩
  let r : GI.Tables.Rates := ⟨⟨t,t,t⟩,t,1⟩
  refine from_screens main cov pol B r t t 1 1 win render 1 ?_
  intro P f hf
  exact ⟨_,RelativeEntry.screens main r CompactPlay.width render,
    selected_ok main cov pol B r t t 1 1 P f 1 hf⟩

/-- Retain a callable table service in the construction above. The
standalone version exposes only the public transport contract. -/
theorem graph_and_explicit (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts)
    {R : Lang.Program} {s : ℕ} (win : HJ.Strings R s) (render : RecoveryPlay.Renders) :
    (∃ p u v, FullBound p u v ∧ LogSquared.Measured p u v) ∧ Explicit.Uniform := by
  obtain ⟨g,⟨S⟩⟩ := graph_and_child main cov pol win render
  exact ⟨g,Explicit.Wire.uniform (k := 38) main S⟩

end GI.LogSquared.Wide.Wire.LinearPlay

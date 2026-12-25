module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionDirectTable

@[expose] public section

/-! # Discharge all stationary queries for the actual tensor grid -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace SampleChart

theorem readOldUnits : ReadsOldUnits := by
  intro α Γ y h i hi a ha _ j k hj hk
  have t := localUnits h i hi a ha j k hj hk
  exact ⟨t.choose,t.choose_spec.1,directTable h a ha t.choose t.choose_spec.2⟩

end SampleChart

namespace JobTape

theorem renderMoving (t : MotionQueries) (q : SolverInputs) : JobTape.ReadsObserved :=
  renderMotion SampleChart.readOldWidths SampleChart.readOldUnits t q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

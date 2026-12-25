module

public import Isomorphism.LogSquared.LocalRAM.RowPlans

@[expose] public section

/-! # The restoration query of a join follows the bilateral plan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.Faithful.Linked GI.Faithful.Ordinary.Frame

variable {d : ℕ} {g : Internal d} {R : Frame g} (hd : 5 ≤ d) (m : ℕ)
    (z : GeneratorCoset (g.cover.group × g.cover.group))

variable (s : R.Stage true) (J : s.Joined z) (fee : ℕ)
    (y : Option (Expanded z s)) (r : J.Answers)

include hd m in
theorem path_late : (J.answer fee y).requests r = (late hd m z s J).path y r := by
  rw [GI.Quartic.OrdinaryRAM.Regular.Comparison.Late.requests]
  rfl

include hd m in
theorem result_late : (J.answer fee y).run r = (late hd m z s J).result y r := by
  rw [GI.Quartic.OrdinaryRAM.Regular.Comparison.Late.result]
  rfl

end Bilateral
end GI.LogSquared.Wide.Wire
end

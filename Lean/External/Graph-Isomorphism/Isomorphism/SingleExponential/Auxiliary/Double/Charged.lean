module

public import GIMachine.Auxiliary.SingleExponential.Double.Probe
public import Isomorphism.SingleExponential.Auxiliary.Double.Size

@[expose] public section

/-!
# The displayed root after scaling the dimension charge

The degree, generator order, action and encoded data are unaffected
by the extra charge used for translated orbit entries.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection

namespace Job

variable (j : Job)

theorem volume_charged : j.volume ≤ Adaptive.volume j.charged j.env := by
  change j.degree + j.dimension + j.env + 2 ≤ j.degree + 8 * j.dimension + j.env + 2
  omega

theorem charged_size : j.payload.length ≤ Adaptive.volume j.charged j.env ^ 26 :=
  j.data_size.trans (Nat.pow_le_pow_left j.volume_charged _)

theorem charged_action : Adaptive.action j.charged = j.u := rfl

end Job

end GI.RAM.Auxiliary.SingleExponential.Double

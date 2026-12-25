module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionIdleMatrix

@[expose] public section

/-! # Package a single coefficient including its dependent source digit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


namespace TensorEntry.Grid
variable {F : Type} [Field F] (z : Grid F)

abbrev origin (x : z.X) := z.M.π z.g x

abbrev value (x : z.X) (r : Fin (z.width x)) (s : Fin (z.width (z.origin x))) :=
  z.M.localMatrix z.active z.g x r s

theorem idle (x : z.X) (he : z.origin x = x) (hv : ∀ v, z.M.move z.g v x = v x)
    (hw : z.width x = 1) (r : Fin (z.width x)) (s : Fin (z.width (z.origin x))) :
    z.value x r s = 1 :=
  TensorEntry.eval_line z.M z.active z.g x he hv hw r s

end TensorEntry.Grid

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

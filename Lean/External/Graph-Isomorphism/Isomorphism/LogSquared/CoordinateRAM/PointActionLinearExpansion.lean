module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldChart
public import Isomorphism.LogSquared.CoordinateRAM.PointActionMatrixUnit

@[expose] public section

/-! # Expand a linear image using one flat scan of the matrix units -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace OldTape
open Module GI.LogSquared.Coordinates.Native.TensorIndex

section
variable {F E S : Type} [Field F] [AddCommGroup E] [Module F E] {m : ℕ}
    (d : Basis (Fin m) F E) (T : End F E) (f : End F E →ₗ[F] Matrix S S F)

theorem flatExpansion :
    (∑ z : Fin (m*m), LinearMap.toMatrixAlgEquiv d T
      (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 •
      f (axisUnit d (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2)) = f T := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun u : Fin m × Fin m =>
      LinearMap.toMatrixAlgEquiv d T u.1 u.2 • f (axisUnit d u.1 u.2)),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← map_smul,← map_sum]
  congr 1
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.toMatrixAlgEquiv_apply]
  exact TensorEntry.sum_units d T v

end
end OldTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

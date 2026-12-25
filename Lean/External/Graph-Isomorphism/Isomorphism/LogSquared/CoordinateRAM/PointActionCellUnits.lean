module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCellWidths

@[expose] public section

/-! # Matrix units in one dimension and under a transported basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


namespace TensorEntry
open Module GI.Vector.Coordinates.Decompose

variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] {m : ℕ}

theorem singleton_unit (b : Basis (Fin m) F U) (hm : m = 1) (r s : Fin m) :
    Units.matrix b r s = 1 := by
  subst m
  apply b.ext
  intro j
  rw [Units.on_basis, ite_eq_left (Subsingleton.elim j s), Subsingleton.elim r j]
  rfl

theorem carried_unit (E : U ≃ₗ[F] V) (b : Basis (Fin m) F V)
    (t : Σ n : ℕ, Basis (Fin n) F U) (h : t = ⟨_, b.map E.symm⟩)
    (r s : Fin t.1) (u : U) :
    E (Units.matrix t.2 r s u) =
      Units.matrix b (Fin.cast (congrArg Sigma.fst h) r) (Fin.cast (congrArg Sigma.fst h) s) (E u) := by
  subst t
  suffices w : E.toLinearMap.comp (Units.matrix (b.map E.symm) r s) =
      (Units.matrix b r s).comp E.toLinearMap from DFunLike.congr_fun w u
  apply (b.map E.symm).ext
  intro j
  rw [LinearMap.comp_apply, Units.on_basis, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe, Basis.map_apply, LinearEquiv.apply_symm_apply, Units.on_basis]
  split <;> simp

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

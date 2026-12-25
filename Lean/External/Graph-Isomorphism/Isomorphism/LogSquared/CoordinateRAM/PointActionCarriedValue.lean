module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionRowOne

@[expose] public section

/-! # Reframing an operator preserves each matrix entry in the transported basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open Module GI.Vector.Coordinates
namespace TensorEntry
variable {F H U V : Type} [Field F] [Group H] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] {m : ℕ}

theorem carried_value (E : U ≃ₗ[F] V) (b : Basis (Fin m) F V)
    (t : Σ n : ℕ, Basis (Fin n) F U) (h : t = ⟨_, b.map E.symm⟩)
    (A : Normalized F H V) (g : H) (r s : Fin t.1) :
    t.2.repr ((A.reframe E).act g (t.2 s)) r =
      b.repr (A.act g (b (Fin.cast (congrArg Sigma.fst h) s)))
        (Fin.cast (congrArg Sigma.fst h) r) := by
  subst t
  simp only [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    Normalized.reframe_apply, Basis.map_apply, LinearEquiv.apply_symm_apply]
  rfl

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

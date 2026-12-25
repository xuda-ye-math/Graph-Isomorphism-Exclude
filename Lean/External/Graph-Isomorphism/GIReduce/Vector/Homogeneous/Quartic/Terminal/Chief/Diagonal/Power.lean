module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Matrix

@[expose] public section

/-!
# Pure powers and the original fourth action

The extension to the same field preserves pure vectors and intertwines
the entire original action. Indices of the resulting matrix are those
of the fourfold ambient basis in the input order.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open Module GI.Vector.Coordinates Decompose.Effective
open FourthPower

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0,0} p P d)

open scoped Kronecker

theorem fourthExtension_power (x : N.V) :
    N.fourthExtension (N.power x) = N.powerOver N.powerBase.K x := by
  rw [N.fourthExtension_apply,N.powerOver_eq]

theorem fourthExtension_act (g : N.G) (z : N.Fourth) :
    N.fourthExtension (N.fourthAction.act g z) =
      (N.actionOver N.powerBase.K).act g (N.fourthExtension z) := by
  rw [N.fourthExtension_apply,N.fourthExtension_apply,N.actionOver_extend]

theorem power_repr (x : N.V) (a : Four N.ambientIndex) :
    N.ambientFourthBasis.repr (N.power x) a =
      (N.ambientBasis.repr x a.1.1 * N.ambientBasis.repr x a.1.2) *
      (N.ambientBasis.repr x a.2.1 * N.ambientBasis.repr x a.2.2) := by
  rcases a with ⟨⟨i,j⟩,r,s⟩
  simp only [ambientFourthBasis,fourBasis,power,FourthPower.tensor,
    Basis.tensorProduct_repr_tmul_apply,smul_eq_mul]
  ac_rfl

abbrev fourthActionMatrix (g : N.G) :=
  LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (N.fourthAction.act g)

theorem fourthActionMatrix_eq (g : N.G) :
    let T := Chief.ambientAction N g
    N.fourthActionMatrix g = (T ⊗ₖ T) ⊗ₖ (T ⊗ₖ T) :=
  (Chief.four_matrix N.ambientBasis (N.powerBase.representation.act g)).symm

end GI.Vector.Affine.Frame


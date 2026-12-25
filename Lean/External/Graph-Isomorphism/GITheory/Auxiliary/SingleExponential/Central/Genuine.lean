module

public import GITheory.Auxiliary.SingleExponential.Central.Rows
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Genuine transport in a tensor product of reciprocal lifts

The representation on the first coordinates is written in row order.
Its tensor with the small action kills the entire kernel of the label
map, so any representative of a label computes the same genuine matrix.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open GI.Position.Batches GI.Auxiliary.Projection GI.FiniteAlgebra
open Module Matrix.GeneralLinearGroup

variable {I G F V : Type} [Fintype I] [DecidableEq I] [Group G] [Field F]
    [AddCommGroup V] [Module F V] (b : Basis I F V)

namespace Rows

def coordinates : RowEnd F V →* Matrix I I F where
  toFun f := (LinearMap.toMatrix b b f.unop).transpose
  map_one' := by rw [MulOpposite.unop_one,LinearMap.toMatrix_one,Matrix.transpose_one]
  map_mul' f g := by rw [MulOpposite.unop_mul,LinearMap.toMatrix_mul,Matrix.transpose_mul]

def display : (RowEnd F V)ˣ →* GL I F := Units.map (coordinates b)

theorem display_entry (f : (RowEnd F V)ˣ) (i j : I) :
    display b f i j = b.repr (push (b i) f) j :=
  LinearMap.toMatrix_apply b b f.val.unop j i

theorem display_scalar (f : (RowEnd F V)ˣ) (c : Fˣ)
    (h : ∀ v, push v f = c.val • v) : display b f = Matrix.GeneralLinearGroup.scalar I c := by
  apply Units.ext
  ext i j
  rw [display_entry,h,map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply,
    coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply]
  by_cases he : i = j <;> simp [he]

end Rows

namespace Matrices

variable [Nontrivial V] (ρ : ProjectiveRight F G V) (one : ∀ x, ρ.act 1 x = x)
    (A : Action (extension ρ one))

def combined : group ρ one →* GL (I × A.I) F :=
  Tensor.two.comp (((Rows.display b).comp (matrix ρ one)).prod A.ρ)

theorem vanishes : (label ρ one).ker ≤ (combined b ρ one A).ker := by
  intro x hx
  let z : (label ρ one).ker := ⟨x,hx⟩
  let c := coefficient ρ one z
  have h₁ := Rows.display_scalar b (matrix ρ one z.val) c (pushes ρ one z)
  have h₂ : A.ρ z.val = Matrix.GeneralLinearGroup.scalar A.I c⁻¹ := A.prescribed z
  change Tensor.two (Rows.display b (matrix ρ one z.val),A.ρ z.val) = 1
  rw [h₁,h₂,← Tensor.together,Tensor.left_scalar,Tensor.right_scalar,map_inv,mul_inv_cancel]

def genuine : G →* GL (I × A.I) F :=
  (GI.Simple.descend (label ρ one) (onto ρ one) _ (vanishes b ρ one A)).choose

theorem apply_lift (x : group ρ one) :
    genuine b ρ one A (label ρ one x) =
      Tensor.two (Rows.display b (matrix ρ one x),A.ρ x) :=
  (GI.Simple.descend (label ρ one) (onto ρ one) _ (vanishes b ρ one A)).choose_spec x

theorem apply_original (g : G) :
    genuine b ρ one A g = Tensor.two (Rows.display b (rowUnit (ρ.act g)),(partner ρ one A).act g) :=
  apply_lift b ρ one A (lift ρ one g)

end Matrices
end GI.Auxiliary.SingleExponential.Central

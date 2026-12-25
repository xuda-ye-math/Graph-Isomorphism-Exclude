module

public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Extension
public import GITheory.Auxiliary.Residue.Tensor

@[expose] public section

/-!
# Naturality of the extended fourth-power representation

On the entire tensor space the fourth power of the extended action
intertwines with the scalar extension of the original fourth power.
This also covers mixed tensors in small characteristic.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.FourthPower

open Module TensorProduct GI.FiniteAlgebra

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (D : Type*) [Field D] [Algebra K D]

def change (ρ : LinearRight K G V) : LinearRight D G (D ⊗[K] V) where
  act g := (ρ.act g).baseChange D
  act_one x := by
    rw [show ρ.act 1 = LinearMap.id from LinearMap.ext ρ.act_one,LinearMap.baseChange_id]
    rfl
  act_mul g h x := by
    rw [show ρ.act (g*h) = (ρ.act h).comp (ρ.act g) from LinearMap.ext (ρ.act_mul g h),
      LinearMap.baseChange_comp]
    rfl

def diagonalFour (ρ : LinearRight K G V) : LinearRight K G (Space K V) :=
  let pair := GI.Auxiliary.Residue.diagonal ρ ρ
  GI.Auxiliary.Residue.diagonal pair pair

theorem diagonalFour_tensor (ρ : LinearRight K G V) (g : G) (x : V) :
    (diagonalFour ρ).act g (tensor K x) = tensor K (ρ.act g x) := by
  simp only [diagonalFour,tensor,GI.Auxiliary.Residue.diagonal_pure]

theorem distribute_pair (T : V →ₗ[K] V) (a : D) (x : V ⊗[K] V) :
    AlgebraTensorModule.distribBaseChange K D V V (a ⊗ₜ[K] TensorProduct.map T T x) =
      TensorProduct.map (T.baseChange D) (T.baseChange D)
        (AlgebraTensorModule.distribBaseChange K D V V (a ⊗ₜ[K] x)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,tmul_add,tmul_add,map_add,map_add,map_add,hx,hy]
  | tmul x y => rfl

local instance spaceGroup : AddCommGroup (Space K V) := TensorProduct.addCommGroup

local instance spaceModule : Module K (Space K V) := TensorProduct.instModule

theorem distribute_act (ρ : LinearRight K G V) (g : G) (a : D) (x : Space K V) :
    distribute K D V (a ⊗ₜ[K] (diagonalFour ρ).act g x) =
      (diagonalFour (change D ρ)).act g (distribute K D V (a ⊗ₜ[K] x)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,tmul_add,tmul_add,map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    simp only [distribute,diagonalFour,GI.Auxiliary.Residue.diagonal_pure,
      LinearEquiv.trans_apply,AlgebraTensorModule.distribBaseChange_tmul,TensorProduct.congr_tmul]
    exact congrArg₂ (TensorProduct.tmul D) (distribute_pair D (ρ.act g) a x)
      (distribute_pair D (ρ.act g) 1 y)

theorem natural (ρ : LinearRight K G V) (g : G) (z : D ⊗[K] Space K V) :
    distribute K D V ((change D (diagonalFour ρ)).act g z) =
      (diagonalFour (change D ρ)).act g (distribute K D V z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul a x => exact distribute_act D ρ g a x

end GI.Vector.Affine.Frame.FourthPower

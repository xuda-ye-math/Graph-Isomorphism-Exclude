module

public import GITheory.Auxiliary.Residue.Layers

@[expose] public section

/-!
# Compressed multiplication tests

The two factors have dimensions at most the ambient algebra dimension
and the original input dimension. Neither factor is a free word space.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {E : Type*} [AddCommGroup E] [Module F E]
variable {A : Type*} [Ring A] [Algebra F A]
variable {G : Type*} [Group G]

def times (f : E →ₗ[F] A) (g : D →ₗ[F] A) : E ⊗[F] D →ₗ[F] A :=
  (LinearMap.mul' F A).comp (TensorProduct.map f g)

theorem times_pure (f : E →ₗ[F] A) (g : D →ₗ[F] A) (x : E) (y : D) :
    times f g (x ⊗ₜ[F] y) = f x * g y := by
  rw [times,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply]

theorem times_range (f : E →ₗ[F] A) (g : D →ₗ[F] A) :
    (times f g).range = f.range * g.range := by
  refine le_antisymm ?_ (Submodule.mul_le.mpr ?_)
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul x y =>
      rw [times_pure]
      exact Submodule.mul_mem_mul ⟨x,rfl⟩ ⟨y,rfl⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨x ⊗ₜ[F] y,times_pure f g x y⟩

def diagonal (α : LinearRight F G E) (ρ : LinearRight F G D) :
    LinearRight F G (E ⊗[F] D) where
  act h := TensorProduct.map (α.act h) (ρ.act h)
  act_one z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,ha,hb]
    | tmul x y => rw [TensorProduct.map_tmul,α.act_one,ρ.act_one]
  act_mul g h z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | tmul x y => rw [TensorProduct.map_tmul,α.act_mul,ρ.act_mul,
        TensorProduct.map_tmul,TensorProduct.map_tmul]

theorem diagonal_pure (α : LinearRight F G E) (ρ : LinearRight F G D) (g : G) (x : E) (y : D) :
    (diagonal α ρ).act g (x ⊗ₜ[F] y) = (α.act g x) ⊗ₜ[F] (ρ.act g y) :=
  TensorProduct.map_tmul _ _ _ _

end GI.Auxiliary.Residue

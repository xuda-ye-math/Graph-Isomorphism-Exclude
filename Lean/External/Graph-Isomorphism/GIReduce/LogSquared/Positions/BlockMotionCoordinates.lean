module

public import GIReduce.LogSquared.Positions.BlockMotionActionFormula

@[expose] public section

/-!
# Choose a basis of each multiplicity space, including zero multiplicity
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {I : Type} (K : I → Type) [∀ i, Field (K i)] (d : I → ℕ) [DecidableEq I]
    [∀ i, NeZero (d i)] (Z : Type) [AddCommGroup Z] [Module (ProductRing K d) Z] [Finite Z]
open Module

def count (i : I) := finrank (K i) (corner K d Z i)

def axes (i : I) : corner K d Z i ≃ₗ[K i] (Fin (count K d Z i) → K i) :=
  (finBasis (K i) (corner K d Z i)).equivFun

abbrev Rectangles := ∀ i, Arrays (K i) (count K d Z i) (d i)

def blocks : Z →+ Rectangles K d Z where
  toFun z i := Matrix.of fun r t => axes K d Z i (pick K d Z i t z) r
  map_zero' := by
    funext i
    ext r t
    simp
  map_add' x y := by
    funext i
    ext r t
    simp

theorem blocks_bijective [Fintype I] : Function.Bijective (blocks K d Z) := by
  constructor
  · intro x y he
    apply (unpack_bijective K d Z).injective
    funext i t
    apply (axes K d Z i).injective
    funext r
    exact congrArg (fun z : Rectangles K d Z => z i r t) he
  · intro x
    let m : Columns K d Z := fun i t => (axes K d Z i).symm (fun r => x i r t)
    obtain ⟨z,hz⟩ := (unpack_bijective K d Z).surjective m
    refine ⟨z,?_⟩
    funext i
    ext r t
    change axes K d Z i (unpack K d Z z i t) r = _
    rw [hz]
    exact congrFun ((axes K d Z i).apply_symm_apply (fun l => x i l t)) r

theorem blocks_smul (a : ProductRing K d) (z : Z) (i : I) :
    blocks K d Z (a • z) i = blocks K d Z z i * (a i).transpose := by
  ext r t
  change axes K d Z i (pick K d Z i t (a • z)) r = _
  rw [pick_action,map_sum,Finset.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end


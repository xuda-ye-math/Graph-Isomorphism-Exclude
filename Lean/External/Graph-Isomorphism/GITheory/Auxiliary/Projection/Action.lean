module

public import GITheory.Auxiliary.Projection.Question
public import GITheory.Position.Batches.Alignment

@[expose] public section

/-!
# Reading genuine matrices as a corrected linear action

The same algebra and the same ambient vectors can be used by the
subspace unit test for a fixed permutation label.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

def asEquiv (p : (RowEnd F V)ˣ) : V ≃ₗ[F] V where
  toFun x := push x p
  map_add' := map_add p.val.unop
  map_smul' := map_smul p.val.unop
  invFun x := push x p⁻¹
  left_inv := push_inv p
  right_inv := inv_push p

namespace Side

variable (A : Side F G V)

def context : Context F G V A.coeff where
  action := {
    act g := asEquiv (A.action g)
    act_mul g h := by
      refine ⟨1,fun z => ?_⟩
      rw [map_mul, Units.val_one, one_smul]
      rfl }
  one z := by change push z (A.action 1) = z; rw [map_one,push_one]
  commutes := by
    intro g z a
    exact congrArg (fun r : RowEnd F V => r.unop z) (A.commute g a.val a.property).symm

theorem context_move (g : G) (u : A.coeffˣ) :
    A.context.move g u = asEquiv (A.matrix (g,u)) := by
  ext v
  rfl

variable {A} {D : Subalgebra F (RowEnd F V)}
    (h : Cross A.operators D)

include h in
theorem map_space (x : V) (g : G) (u : A.coeffˣ) :
    (space D x).map (A.context.move g u).toLinearMap =
      space D (push x (A.matrix (g,u))) := by
  ext y
  rw [context_move,Submodule.mem_map]
  let p := A.matrix (g,u)
  have hp := A.mat_mem (g,u)
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (move_space h hp).mpr hz
  · intro hy
    have he : push (push y p⁻¹) p ∈ space D (push x p) := by rwa [inv_push]
    exact ⟨push y p⁻¹,(move_space h hp).mp he,inv_push p _⟩

include h in
theorem aligns_iff [Module.Finite F D] (g : G) :
    A.context.aligns (space D x) (space D y) g ↔ g ∈ A.question D x y := by
  simp only [Context.aligns,map_space h,unit_test,question,Set.mem_ofPred_eq]

end Side

end GI.Auxiliary.Projection

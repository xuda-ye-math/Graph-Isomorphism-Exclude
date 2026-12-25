module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Regroup
public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Natural

@[expose] public section

/-!
# Tensor powers of projective motions

When a slot moves, the two descriptions of its source index can
differ definitionally. The tensor law below works on sections, with
one specialization at that common index.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.Vector.Affine.Frame GI.FiniteAlgebra
open scoped TensorProduct

variable {F X U G : Type} [Field F] [AddCommGroup U] [Module F U]
    {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [Group G]

theorem double_compare {i j : X} (h : i = j) (a : V i ≃ₗ[F] U) (b : V j ≃ₗ[F] U)
    (c : Fˣ) (hc : ∀ v : ∀ x, V x, a (v i) = (c : F) • b (v j))
    (z : ∀ x, V x ⊗[F] V x) :
    TensorProduct.congr a a (z i) = ((c^2 : Fˣ) : F) • TensorProduct.congr b b (z j) := by
  classical
  subst j
  have he (v : V i) : a v = (c : F) • b v := by
    simpa only [Function.update_self] using hc (Function.update (fun _ => 0) i v)
  generalize z i = w
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | tmul x y =>
    rw [TensorProduct.congr_tmul,TensorProduct.congr_tmul,he,he,
      TensorProduct.smul_tmul_smul,sq,Units.val_mul]

namespace TensorMotion

variable (M : TensorMotion F V G)

def twice : TensorMotion F (fun i => V i ⊗[F] V i) G where
  π := M.π
  lift g i := TensorProduct.congr (M.lift g i) (M.lift g i)
  one i v := by
    have h : M.π 1 i = i := by rw [map_one]; rfl
    have he := double_compare h (M.lift 1 i) (LinearEquiv.refl F (V i)) 1
      (fun x => by rw [M.one,Units.val_one,one_smul]; rfl) v
    simpa using he
  mul g h i := by
    obtain ⟨c,hc⟩ := M.mul g h i
    have e : M.π (g*h) i = M.π g (M.π h i) := by rw [map_mul]; rfl
    refine ⟨c^2,fun z => ?_⟩
    have he := double_compare e (M.lift (g*h) i)
      ((M.lift g (M.π h i)).trans (M.lift h i)) c hc z
    rw [TensorProduct.congr_trans,LinearEquiv.trans_apply] at he
    exact he

def fourth : TensorMotion F (fun i => FourthPower.Space F (V i)) G :=
  M.twice.twice

theorem fourth_lift (g : G) (i : X) :
    M.fourth.lift g i = Coordinates.fourth F (M.lift g i) := rfl

end TensorMotion
end GI.Vector.Coordinates

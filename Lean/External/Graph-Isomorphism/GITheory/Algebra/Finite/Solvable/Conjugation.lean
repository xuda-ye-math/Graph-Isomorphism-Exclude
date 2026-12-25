module

public import GITheory.Algebra.Finite.Affine.Window
public import GITheory.Algebra.Finite.Solvable.Alternative
public import GITheory.Algebra.Finite.Solvable.Reduced

@[expose] public section

/-!
# Conjugating a normalized operator algebra

Conjugation is a right action by algebra automorphisms. It therefore
permutes primitive labels. The ranges of their operators transform
under the original representation in exactly the same way.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module
open scoped IsMulCommutative

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V)

def equiv (g : G) : V ≃ₗ[F] V where
  toLinearMap := ρ.act g
  invFun := ρ.act g⁻¹
  left_inv := fun x => ρ.vectors.act_inv x g
  right_inv := fun x => ρ.vectors.inv_act x g

theorem onEnd_eq (g : G) (T : End F V) :
    ρ.onEnd.act g T = LinearEquiv.conjAlgEquiv F (ρ.equiv g) T := rfl

theorem onEnd_act (g h : G) : ρ.onEnd.act g (ρ.act h) = ρ.act (g⁻¹*h*g) := by
  rw [ρ.act_mul_op,ρ.act_mul_op]
  rfl

def Normalizes (B : Subalgebra F (End F V)) : Prop :=
  ∀ g T, T ∈ B → ρ.onEnd.act g T ∈ B

theorem normalizes_adjoin (s : Set (End F V)) (h : ∀ g T, T ∈ s → ρ.onEnd.act g T ∈ s) :
    ρ.Normalizes (Algebra.adjoin F s) := by
  intro g T hT
  let e := (LinearEquiv.conjAlgEquiv F (ρ.equiv g)).toAlgHom
  have he : Algebra.adjoin F s ≤ (Algebra.adjoin F s).comap e :=
    Algebra.adjoin_le (fun T ht => Algebra.subset_adjoin (h g T ht))
  exact he hT

theorem normalizes_self : ρ.Normalizes ρ.operators := by
  apply ρ.normalizes_adjoin
  rintro g _ ⟨h,rfl⟩
  exact ⟨_,(ρ.onEnd_act g h).symm⟩

variable {B : Subalgebra F (End F V)} (h : ρ.Normalizes B)

def onAlgebra (g : G) : B ≃ₐ[F] B where
  toFun b := ⟨ρ.onEnd.act g b.val,h g _ b.property⟩
  invFun b := ⟨ρ.onEnd.act g⁻¹ b.val,h g⁻¹ _ b.property⟩
  left_inv b := Subtype.ext (ρ.onEnd.vectors.act_inv b.val g)
  right_inv b := Subtype.ext (ρ.onEnd.vectors.inv_act b.val g)
  map_mul' b c := Subtype.ext (map_mul (LinearEquiv.conjAlgEquiv F (ρ.equiv g)) b.val c.val)
  map_add' b c := Subtype.ext (map_add (ρ.onEnd.act g) b.val c.val)
  commutes' c := Subtype.ext ((LinearEquiv.conjAlgEquiv F (ρ.equiv g)).commutes c)

def onLabels : RightAction G (Label B) where
  act b g := labelPerm (ρ.onAlgebra h g).toRingEquiv b
  act_one b := Subtype.ext (Subtype.ext (ρ.onEnd.act_one b.val.val))
  act_mul b g k := Subtype.ext (Subtype.ext (ρ.onEnd.act_mul g k b.val.val))

theorem move_label (b : Label B) (g : G) :
    ((ρ.onLabels h).act b g).val.val = ρ.onEnd.act g b.val.val := rfl

theorem move_range (b : Label B) (g : G) :
    ρ.subspaces.act b.val.val.range g = ((ρ.onLabels h).act b g).val.val.range := by
  rw [ρ.subspaces_act,move_label,← LinearMap.range_comp]
  have he : ρ.onEnd.act g b.val.val = ((ρ.act g).comp b.val.val).comp (ρ.act g⁻¹) := rfl
  rw [he,eq_comm,LinearMap.range_comp,LinearMap.range_eq_top.mpr (ρ.bijective g⁻¹).2,Submodule.map_top]

theorem conjugate_trivial [IsMulCommutative B] (hg : ∀ g, ρ.act g ∈ B)
    (b : Label B) (g : G) : (ρ.onLabels h).act b g = b := by
  apply Subtype.ext
  apply Subtype.ext
  rw [move_label]
  have hc := setLike_mul_comm (hg g) b.val.property
  apply LinearMap.ext
  intro v
  change (ρ.act g * b.val.val) (ρ.act g⁻¹ v) = b.val.val v
  rw [hc,mul_apply_eq_comp,show ρ.act g (ρ.act g⁻¹ v) = v from ρ.vectors.inv_act v g]

end GI.FiniteAlgebra.LinearRight

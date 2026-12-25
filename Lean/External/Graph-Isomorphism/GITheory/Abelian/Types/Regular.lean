module

public import GITheory.Abelian.Types.Separating

@[expose] public section

/-!
# Recovering a linear kernel as one vector stabilizer

The carrier is the image of the group algebra. Its identity element
has trivial stabilizer in the faithful image, so the full preimage of
one vector answer supplies the required linear kernel.
-/

namespace GI.Abelian.Types.Regular

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ρ : LinearRight F G V} {τ : LinearRight F G W}

variable (τ)

def multiplier (u : τ.left.range) : τ.operators :=
  ⟨u.val.symm.toLinearMap,by
    obtain ⟨_,g,rfl⟩ := u
    change (τ.left g).symm.toLinearMap ∈ τ.operators
    exact τ.act_mem g⟩

theorem multiplier_apply (g : G) (x : W) :
    (multiplier τ (τ.left.rangeRestrict g)).val x = τ.act g x := rfl

theorem multiplier_one : multiplier τ 1 = 1 := by
  exact Subtype.ext (LinearMap.ext fun _ => rfl)

theorem multiplier_mul (g h : τ.left.range) :
    multiplier τ (g*h) = multiplier τ h * multiplier τ g := by
  exact Subtype.ext (LinearMap.ext fun _ => rfl)

def action : LinearRight F τ.left.range τ.operators where
  act g := LinearMap.mulLeft F (multiplier τ g)
  act_one x := by rw [LinearMap.mulLeft_apply,multiplier_one,one_mul]
  act_mul g h x := by
    simp only [LinearMap.mulLeft_apply,multiplier_mul,mul_assoc]

theorem apply (g : G) (T : τ.operators) (x : W) :
    ((action τ).act (τ.left.rangeRestrict g) T).val x = τ.act g (T.val x) := rfl

theorem fixes (g : τ.left.range) : (action τ).act g 1 = 1 ↔ g = 1 := by
  constructor
  · intro h
    change multiplier τ g * 1 = 1 at h
    rw [mul_one] at h
    have he : g.val.symm = LinearEquiv.refl F W :=
      LinearEquiv.ext fun x => LinearMap.congr_fun (congrArg Subtype.val h) x
    exact Subtype.ext (congrArg LinearEquiv.symm he)
  · rintro rfl
    exact (action τ).act_one _

theorem faithful : Function.Injective (action τ).left := by
  apply ((action τ).left.ker_eq_bot_iff).mp
  apply bot_unique
  intro g hg
  have he : (action τ).act g⁻¹ 1 = 1 :=
    LinearEquiv.congr_fun (MonoidHom.mem_ker.mp hg) 1
  exact inv_eq_one.mp ((fixes τ _).mp he)

theorem preimage :
    τ.left.rangeRestrict ⁻¹' {g | (action τ).act g 1 = 1} = (τ.left.ker : Set G) := by
  ext g
  rw [Set.mem_preimage,Set.mem_ofPred_eq,fixes]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end GI.Abelian.Types.Regular

module

public import GITheory.Group.Affine.Irreducible
public import GITheory.Algebra.Finite.Solvable.Alternative

@[expose] public section

/-!
# A coordinate equation in an elementary normal subgroup

For two homomorphisms agreeing modulo the subgroup, the quotient
of their values is a right cocycle. Its linear image factors through
the first homomorphism. In particular solvability of the target
suffices even when the source is an arbitrary permutation cover.
-/

namespace GI.Faithful.Layer

open FiniteAlgebra
open scoped IsMulCommutative

variable {G H : Type*} [Group G] [Group H] (M : Subgroup G)
    (σ τ : H →* G) (h : ∀ a, (σ a)⁻¹ * τ a ∈ M)

def offset (a : H) : Additive M := Additive.ofMul ⟨_,h a⟩

theorem offset_iff (a : H) (u v : G) (hm : u * v⁻¹ ∈ M) :
    offset M σ τ h a = Additive.ofMul (⟨_,hm⟩ : M) ↔ σ a * u = τ a * v := by
  rw [offset,Additive.ofMul.injective.eq_iff,Subtype.mk.injEq,inv_mul_eq_iff_eq_mul,
    ← mul_assoc,eq_comm,mul_inv_eq_iff_eq_mul]

variable [M.Normal] [IsMulCommutative M] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) (Additive M)]

def conjugate : LinearRight (ZMod p) H (Additive M) where
  act a := (GI.Affine.representation M p ((σ a)⁻¹)).toLinearMap
  act_one x := by simp
  act_mul a b x := by simp

theorem conjugate_left :
    (conjugate M σ p).left = (GI.Affine.representation M p).comp σ := by
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro x
  rw [LinearRight.left_apply]
  change GI.Affine.representation M p (σ g⁻¹)⁻¹ x = GI.Affine.representation M p (σ g) x
  rw [map_inv σ,inv_inv]

theorem conjugate_solvable [Group.IsSolvable G] :
    Group.IsSolvable (conjugate M σ p).left.range := by
  rw [conjugate_left,MonoidHom.range_comp]
  exact Group.isSolvable_of_surjective ((GI.Affine.representation M p).subgroupMap_surjective σ.range)

theorem offset_cocycle : (conjugate M σ p).Cocycle (offset M σ τ h) := by
  intro a b
  apply Additive.toMul.injective
  apply Subtype.ext
  change (σ (a*b))⁻¹ * τ (a*b) =
    (MulAut.conjNormal (σ b)⁻¹ (⟨_,h a⟩ : M)).val * ((σ b)⁻¹ * τ b)
  rw [MulAut.conjNormal_apply,map_mul,map_mul,mul_inv_rev,inv_inv]
  simp only [mul_assoc,mul_inv_cancel_left]

end GI.Faithful.Layer

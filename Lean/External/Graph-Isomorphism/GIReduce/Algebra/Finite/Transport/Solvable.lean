module

public import GITheory.Algebra.Finite.Solvable.Alternative

@[expose] public section

/-!
# Solvability of images, allowing an arbitrary permutation cover

A derived word in a subgroup of the cover is again a derived
word in the cover. Thus every action killing the original kernel
has solvable image, including actions on a subspace or a quotient.
-/

namespace GI.FiniteAlgebra

theorem solvable_range_via {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]
    (f : G →* K) (q : H →* G) (g : H →* L) (hs : Group.IsSolvable f.range)
    (hk : ∀ x, f (q x) = 1 → g x = 1) : Group.IsSolvable g.range := by
  obtain ⟨n,hn⟩ := hs.solvable
  rw [← Subgroup.map_derivedSeries_eq f.rangeRestrict_surjective,Subgroup.map_eq_bot_iff] at hn
  refine ⟨n,?_⟩
  rw [← Subgroup.map_derivedSeries_eq g.rangeRestrict_surjective,Subgroup.map_eq_bot_iff]
  intro x hx
  have hm := Subgroup.map_derivedSeries_le_derivedSeries q n
  have he : f.rangeRestrict (q x) = 1 := hn (hm ⟨x,hx,rfl⟩)
  exact Subtype.ext (hk x (congrArg Subtype.val he))

theorem primitive_kernel_range {G X : Type*} [Group G] [Finite X]
    {π : RightAction G X} (hp : π.Primitive) (hs : Group.IsSolvable π.toPerm.range) :
    π.toPerm.ker.index ≤ Nat.card X ^ 14 := by
  have := hp.nontrivial
  rw [Subgroup.index_ker]
  exact hp.range.solvable_polynomial (by
    rw [RightAction.toPerm_ofPerm]
    exact Subtype.val_injective)

namespace LinearRight

variable {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (ρ : LinearRight F G V)

theorem left_eq_one (g : G) : ρ.left g = 1 ↔ ∀ v, ρ.act g v = v := by
  rw [← inv_inj,← map_inv,inv_one,LinearEquiv.ext_iff]
  simp only [left_apply,inv_inv]
  rfl

def Factors (τ : LinearRight F G W) : Prop := ∀ g, (∀ v, ρ.act g v = v) → ∀ w, τ.act g w = w

theorem factors_solvable (hs : Group.IsSolvable ρ.left.range)
    (τ : LinearRight F G W) (h : ρ.Factors τ) : Group.IsSolvable τ.left.range :=
  solvable_range_via ρ.left (MonoidHom.id G) τ.left hs fun g hg =>
    (τ.left_eq_one g).mpr (h g ((ρ.left_eq_one g).mp hg))

theorem from_source [Group.IsSolvable G] : Group.IsSolvable ρ.left.range :=
  Group.isSolvable_of_surjective ρ.left.rangeRestrict_surjective

end LinearRight
end GI.FiniteAlgebra

module

public import GIReduce.Vector.Affine.Frame

@[expose] public section

/-!
# Changing modules and restricting the original permutation cover

An image bound passes to a new action when the old kernel acts
trivially on it. This criterion covers both invariant subspaces
and quotient spaces, including restrictions to subgroups.
-/

namespace GI.Vector.Affine

theorem bounded_image {G K L : Type*} [Group G] [Group K] [Group L] {d : ℕ}
    (f : G →* K) (g : G →* L) (hb : GammaHat d f.range)
    (hk : ∀ x, f x = 1 → g x = 1) : GammaHat d g.range := by
  have he : f.rangeRestrict.ker ≤ g.rangeRestrict.ker := by
    rw [f.ker_rangeRestrict,g.ker_rangeRestrict]
    exact fun x hx => hk x hx
  let q : {q : G →* g.range // f.rangeRestrict.ker ≤ q.ker} := ⟨g.rangeRestrict,he⟩
  apply GammaHat.of_surjective (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective q) _ hb
  intro a
  obtain ⟨x,rfl⟩ := g.rangeRestrict_surjective a
  exact ⟨f.rangeRestrict x, f.rangeRestrict.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv f.rangeRestrict_surjective) q x⟩

end GI.Vector.Affine

namespace GI.Vector.Affine

open GI.FiniteAlgebra Transport Module

universe u v w
variable {p d : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P d}

namespace Frame

variable (N)

theorem dimension_pos_iff : 0 < N.dimension ↔ Nontrivial N.V := by
  rw [N.dimension_eq,finrank_pos_iff]

theorem dimension_le_width : N.dimension ≤ N.width :=
  (echelon_length _ _).trans (le_max_right _ _)

def change {W : Type v} [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    (τ : LinearRight (ZMod p) N.G W) (a : Coordinates (ZMod p) W)
    (ht : N.action.Factors τ) : Frame.{u,v} p P d where
  G := N.G
  V := W
  π := N.π
  faithful := N.faithful
  points := N.points
  full := N.full
  gens := N.gens
  generated := N.generated
  action := τ
  coords := a
  bounded := bounded_image N.action.left τ.left N.bounded (fun g hg =>
    (τ.left_eq_one g).mpr (ht g ((N.action.left_eq_one g).mp hg)))

def restrict (s : List N.G) : Frame.{u,v} p P d where
  G := listGroup s
  V := N.V
  π := N.π.comap (listGroup s).subtype
  faithful := fun _ _ he => Subtype.ext (N.faithful he)
  points := N.points
  full := N.full
  gens := asMembers (listGroup s) s rfl
  generated := asMembers_generated _ _ _
  action := N.action.comap (listGroup s).subtype
  coords := N.coords
  bounded := by
    let τ := (N.action.comap (listGroup s).subtype).left
    have hl : τ.range ≤ N.action.left.range := by
      rintro _ ⟨g,rfl⟩
      exact ⟨g.val,rfl⟩
    exact GammaHat.of_injective (Subgroup.inclusion hl) (Subgroup.inclusion_injective _) N.bounded

end Frame
end GI.Vector.Affine

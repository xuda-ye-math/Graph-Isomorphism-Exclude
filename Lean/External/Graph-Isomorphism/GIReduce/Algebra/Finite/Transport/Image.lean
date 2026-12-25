module

public import GIReduce.Algebra.Finite.Transport.Solvable

@[expose] public section

/-!
# Pulling the structural alternative back from the image

The classical baseline can use solvability of the image alone.
No effective decomposition relies on this existence proof.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : LinearRight F G V)

def throughImage : LinearRight F ρ.left.range V where
  act g := g.val.symm.toLinearMap
  act_one _ := rfl
  act_mul _ _ _ := rfl

theorem through_act (g : G) :
    ρ.throughImage.act (ρ.left.rangeRestrict g) = ρ.act g := rfl

theorem through_simple (hs : ρ.Simple) : ρ.throughImage.Simple :=
  fun U h => hs U fun g => h (ρ.left.rangeRestrict g)

variable [Finite V] [Nontrivial V]

theorem simple_alternative_image (hi : Group.IsSolvable ρ.left.range) (h : ρ.Simple) :
    (∃ L : Subgroup G, L.index ≤ (finrank F V)^29 ∧ ρ.Commuting L) ∨
    ∃ (m : ℕ) (L : Subgroup G) (W : Fin m → Submodule F V),
      2 ≤ m ∧ L.index ≤ m^14 ∧ ρ.Pieces L m W := by
  rcases ρ.throughImage.simple_alternative (ρ.through_simple h) with
    ⟨L,hl,hc⟩ | ⟨m,L,W,hm,hl,hw⟩
  · exact Or.inl ⟨L.comap ρ.left.rangeRestrict,
      (L.index_comap_of_surjective ρ.left.rangeRestrict_surjective).le.trans hl,
      fun g hg k hk => hc _ hg _ hk⟩
  · exact Or.inr ⟨m,L.comap ρ.left.rangeRestrict,W,hm,
      (L.index_comap_of_surjective ρ.left.rangeRestrict_surjective).le.trans hl,
      hw.1,hw.2.1,fun i g hg => hw.2.2 i _ hg⟩

end GI.FiniteAlgebra.LinearRight

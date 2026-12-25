module

public import GITheory.Group.Height.Outer.Orthogonal.Odd.Derived
public import GITheory.Group.Height.Outer.Orthogonal.Odd.Parity
public import GITheory.Group.Height.Outer.PSp.Lines.Projective

@[expose] public section

/-!
# The derived group outside the two small binary parameters

In characteristic two each nonzero coefficient can be absorbed in
the direction vector. With more than two field elements, additivity
in the coefficient kills the common image in an abelian quotient.
The large isotropic summand argument takes care of the remaining
ranks over the binary field.
-/

namespace GI.Height.OuterBudget.Quad.OddSpace

open GI.Symplectic GI.Height.OuterBudget.Symp

variable {F E A : Type*} [Field F] [Field E] [Algebra F E] [CommGroup A]
  {ℓ : E →ₗ[F] F} (q : Sp ℓ →* A) [Finite F]

theorem coefficient (hc : (2 : F) = 0) {c : F} (h : c ≠ 0) :
    q (scaled ℓ (1,0) c) = q (scaled ℓ (1,0) 1) := by
  obtain ⟨b,rfl⟩ := square_root hc c
  have hb : b ≠ 0 := fun he => h (by rw [he]; simp)
  have hv : ((1,0) : E × E) ≠ 0 := by simp
  simpa only [scaled_smul,one_mul] using direction q (smul_ne_zero hb hv) hv 1

theorem field_image (hc : (2 : F) = 0) (h : 2 < Nat.card F) (c : F) :
    q (scaled ℓ (1,0) c) = 1 := by
  by_cases hz : c = 0
  · rw [hz,scaled_zero,map_one]
  obtain ⟨b,hb,hb'⟩ := avoid_two h
  have he := coefficient q hc hb'
  rw [scaled_add,map_mul,coefficient q hc hb] at he
  rw [coefficient q hc hz]
  exact mul_left_cancel (he.trans (mul_one _).symm)

variable [Finite E]

theorem perfect (hc : (2 : F) = 0) (hℓ : ℓ 1 = 1)
    (hs : 2 < Nat.card F ∨ 4 < Nat.card E) : Group.IsPerfect (Sp ℓ) := by
  let _ := Module.Finite.of_finite (R := F) (M := E)
  let p := Group.Abelianization.of (G := Sp ℓ)
  constructor
  rw [← Group.Abelianization.ker_of]
  apply generated _ hℓ
  intro v c
  change p (scaled ℓ v c) = 1
  by_cases hv : v = 0
  · rw [hv,scaled_zero_vector,map_one]
  rw [direction p hv (show ((1,0) : E × E) ≠ 0 by simp)]
  exact hs.elim (fun h => field_image p hc h c) (fun h => large_image p h c)

end GI.Height.OuterBudget.Quad.OddSpace

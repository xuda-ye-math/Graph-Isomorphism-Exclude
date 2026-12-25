module

public import GITheory.Group.Height.Outer.Opposite.Swap

@[expose] public section

/-!
# A bounded permutation quotient with solvable kernel

The permutation image can be nonsolvable. Its elementary height cost
is linear in the number of positions. A bound on the derived length
of the kernel survives restriction to every subgroup of the source.
-/

namespace GI.Height.OuterBudget.Opposite

open GI.Simple Subgroup

variable {G I : Type} [Group G] [Finite G] [Finite I] {d : ℕ}

theorem at_of_permutation {A : Type} [Group A] [Finite A]
    (π : A →* Equiv.Perm I) (hk : Subgroup.derivedSeries π.ker d = ⊥) (X : Subgroup A) :
    At (d + 256 * multiplier * Nat.card I) X := by
  let f := π.comp X.subtype
  let i : f.ker →* π.ker :=
    (X.subtype.comp f.ker.subtype).codRestrict π.ker (fun x => x.property)
  have hi : Function.Injective i := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun y : π.ker => y.val) e))
  have h : Subgroup.derivedSeries f.ker d = ⊥ := by
    apply bot_unique
    intro x hx
    exact mem_bot.mpr (hi ((trivial_image i hk le_rfl hx).trans i.map_one.symm))
  exact At.kernel f (At.derived h) (At.permutation f.range)

theorem fits_of_permutation_surjective (A : Type) [Group A] [Finite A]
    (q : A →* Outer G) (hq : Function.Surjective q)
    (π : A →* Equiv.Perm I) (hk : Subgroup.derivedSeries π.ker d = ⊥) :
    Fits G (d + 256 * multiplier * Nat.card I) := by
  intro X
  exact (at_of_permutation π hk (X.comap q)).image (q.subgroupComap X)
    (q.subgroupComap_surjective X hq)

omit [Finite I] in
theorem low_of_small_permutation
    (h : Fits G (2 + 256 * multiplier * Nat.card I)) (hc : Nat.card I ≤ 240) : Low G := by
  have hm : 2 + 256 * multiplier * Nat.card I ≤ 2^36 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _).trans (by decide)
  exact ⟨_,(Nat.pow_le_pow_left hm 2).trans ((show (2^36)^2 ≤ 256 * 2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _))),h⟩

theorem low_of_permutation_surjective (A : Type) [Group A] [Finite A]
    (q : A →* Outer G) (hq : Function.Surjective q)
    (π : A →* Equiv.Perm I) (hk : Subgroup.derivedSeries π.ker 2 = ⊥)
    (hc : Nat.card I ≤ 240) : Low G :=
  low_of_small_permutation (fits_of_permutation_surjective A q hq π hk) hc

theorem low_of_permutation {U V : Subgroup G} (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V)
    (swap : ∃ w : G, turn U w = V ∧ turn V w = U)
    (π : localNormalizer U V →* Equiv.Perm I) (hk : Subgroup.derivedSeries π.ker 2 = ⊥)
    (hc : Nat.card I ≤ 240) : Low G :=
  low_of_small_permutation (fits_of_swap gen norm swap (at_of_permutation π hk)) hc

end GI.Height.OuterBudget.Opposite

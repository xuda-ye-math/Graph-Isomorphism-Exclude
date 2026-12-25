module

public import GIE.Slots.Catalog
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Chief
public import GIReduce.Algebra.Finite.Transport.Solvable

@[expose] public section

/-!
# Projective factors pay for their minimum index

The representation on endomorphisms kills precisely the scalar lifts.
Its matrices belong to an algebra of dimension (e²)².
-/

namespace GIE.Slots

open GI GI.FiniteAlgebra Module

variable {K T V : Type} [Field K] [Group T] [AddCommGroup V] [Module K V]

theorem conjugation_faithful [Nontrivial V] (a : ProjectiveRight K T V)
    (faithful : ∀ g, (∃ c : Kˣ, ∀ v, a.act g v = (c : K) • v) → g = 1) :
    Function.Injective a.conjugation.left := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro g hg
  exact faithful g (Vector.Coordinates.Isotropic.Chief.scalar a
    ((a.conjugation.left_eq_one g).mp hg))

theorem projective_index [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [Module.Finite K V]
    (main : GI.CFSG) (a : ProjectiveRight K T V)
    (faithful : ∀ g, (∃ c : Kˣ, ∀ v, a.act g v = (c : K) • v) → g = 1)
    (ht : (Nat.card T : K) ≠ 0) (hv : 2 ≤ finrank K V) :
    Simple.minIndex T ≤ (finrank K V ^ 2)^exponent := by
  have _ : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < finrank K V)
  let f : T →* End K (End K V) :=
    { toFun := fun g => (a.conjugation.left g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y => by rw [map_mul]; rfl }
  have hi : Function.Injective f :=
    LinearEquiv.toLinearMap_injective.comp (conjugation_faithful a faithful)
  have h2 : 2 ≤ finrank K V ^ 2 := (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left hv _)
  apply simple_index main f hi ht h2
  simp only [Module.finrank_linearMap,pow_two,le_refl]

end GIE.Slots

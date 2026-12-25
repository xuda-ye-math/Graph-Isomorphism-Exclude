module

public import GITheory.Vector.Affine.Principal.Independent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# The product bound for independent operator algebras

Removing one factor places every other factor in its centralizer.
This yields the product dimension estimate without constructing
tensor coordinates on the original representation.
-/

namespace GI.Vector.Affine.Slots

open Module

variable {F A B ι : Type*} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] [Module.Finite F B]

theorem centralizer_bound [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A]
    (φ : A →ₐ[F] B) :
    finrank F A * finrank F (Subalgebra.centralizer F (Set.range φ)) ≤ finrank F B := by
  let C := Subalgebra.centralizer F (Set.range φ)
  let b := finBasis F C
  have hi := b.linearIndependent.map' C.val.toLinearMap (LinearMap.ker_eq_bot.mpr
    (fun _ _ => Subtype.ext))
  have h := dimension φ _ (fun i a => (Subalgebra.mem_centralizer_iff F).mp
    (b i).property _ (Set.mem_range_self a)) hi
  rwa [Fintype.card_fin,mul_comm] at h

variable (F) (T : ι → Type*) [∀ i, Ring (T i)] [∀ i, Algebra F (T i)]
  [∀ i, IsSimpleRing (T i)] [∀ i, Algebra.IsCentral F (T i)] [∀ i, Module.Finite F (T i)]

theorem product_bound [Nontrivial B] (s : Finset ι)
    (f : ∀ i ∈ s, T i →ₐ[F] B)
    (h : ∀ i hi j hj, i ≠ j → ∀ x y, f i hi x * f j hj y = f j hj y * f i hi x) :
    (∏ i ∈ s, finrank F (T i)) ≤ finrank F B := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => rw [Finset.prod_empty]; exact finrank_pos
  | @insert i s hi ih =>
    let a := f i (Finset.mem_insert_self i s)
    let C := Subalgebra.centralizer F (Set.range a)
    let g (j) (hj : j ∈ s) := (f j (Finset.mem_insert_of_mem hj)).codRestrict C (by
      intro y
      apply (Subalgebra.mem_centralizer_iff F).mpr
      rintro _ ⟨x,rfl⟩
      exact h i _ j _ (fun e => hi (e.symm ▸ hj)) x y)
    have he (j) (hj : j ∈ s) (k) (hk : k ∈ s) (hne : j ≠ k) (x : T j) (y : T k) :
        g j hj x * g k hk y = g k hk y * g j hj x :=
      Subtype.ext (h j _ k _ hne _ _)
    rw [Finset.prod_insert hi]
    exact (Nat.mul_le_mul_left _ (ih g he)).trans (centralizer_bound a)

end GI.Vector.Affine.Slots

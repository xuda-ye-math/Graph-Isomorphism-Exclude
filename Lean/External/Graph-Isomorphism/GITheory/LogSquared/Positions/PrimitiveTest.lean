module

public import GITheory.LogSquared.Positions.BlockLift

@[expose] public section

/-!
# It suffices to test primitive faithful linear groups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

def PrimitiveTest (E : Type) [Field E] (n : ℕ) : Prop :=
  ∀ {T V : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [AddCommGroup V] [Module E V] [Finite V] (J : Subgroup (V ≃ₗ[E] V)),
    Linear.Primitive J → ∀ p : J →* T, Function.Surjective p → Sees p n

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem reduce_blocks {V : Type} [AddCommGroup V] [Module E V] [Finite V]
    {J : Subgroup (V ≃ₗ[E] V)} (base : PrimitiveTest E n) (hn : 2 ≤ n)
    (hi : Linear.Irreducible J.subtype) (p : J →* T) (hp : Function.Surjective p) :
    Sees p n := by
  classical
  by_cases h : ∀ t, 2 ≤ t → IsEmpty (Linear.Blocks J t)
  · exact base J ⟨hi,h⟩ p hp
  push Not at h
  obtain ⟨m,hm,⟨B⟩⟩ := h
  by_cases hk : B.perm.ker ≤ p.ker
  · exact permutation_case B p hp hk hn
  obtain ⟨i,hs,hi'⟩ := kernel_case B p (Simple.map_ker_eq_top p hp B.perm hk)
  obtain ⟨q,hq,he⟩ := Simple.descend_range (B.restrict i) _ hs hi'
  have := B.smaller hm i
  exact local_lift B p i q hq he (reduce_blocks base hn (B.irreducible i hi).range q hq)
termination_by Nat.card V

theorem simple_of_primitive [Finite E] (base : PrimitiveTest E n) (hn : 2 ≤ n) :
    SimpleTest E n := by
  intro H T V _ _ _ _ _ _ _ _ ρ p hp hk hi
  have : Finite V := Module.finite_of_finite E
  have : Nontrivial V := by
    by_contra! h
    obtain ⟨t,ht⟩ := exists_ne (1 : T)
    obtain ⟨g,rfl⟩ := hp t
    exact ht (hk ((ker_iff ρ g).mpr fun _ => Subsingleton.elim ..))
  exact from_image ρ p hp hk (reduce_blocks base hn (image_irreducible ρ hi))

theorem tuple_of_primitive [Finite E] [FiniteDimensional E V]
    (base : PrimitiveTest E n) (hn : 2 ≤ n) : TupleTest n E V :=
  of_irreducible (simple_of_primitive base hn)

end Test

end GI.LogSquared.Positions
end


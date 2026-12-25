module

public import GITheory.LogSquared.Positions.DerivedTest

@[expose] public section

/-!
# Descending in the group order at fixed vector dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open scoped GI.Linear

def LowerOrder (E V T : Type) [Field E] [AddCommGroup V] [Module E V] [Group T]
    (n d : ℕ) : Prop :=
  ∀ L : Subgroup (V ≃ₗ[E] V), Nat.card L < d → Linear.Irreducible L.subtype →
    ∀ q : L →* T, Function.Surjective q → Sees q n

variable [IsSimpleGroup T] [Group.IsPerfect T] [Finite V] (p : J →* T)

theorem perfect_of_failure (hp : Function.Surjective p) (hj : Linear.Primitive J)
    (hn : 1 ≤ n) (ih : Smaller E T n (Nat.card V)) (hf : ¬ Sees p n)
    (ih' : LowerOrder E V T n (Nat.card J)) : Group.IsPerfect J := by
  let D := commutator J
  let f := J.subtype.comp D.subtype
  have hi : Function.Injective f := J.subtype_injective.comp D.subtype_injective
  have hm := derived_onto p hp
  have hd := normal_irreducible p hj hn ih hf D (centralizer_killed p hm)
  have hs : Function.Surjective (p.comp D.subtype) := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range]
    exact hm
  obtain ⟨q,hq,he⟩ := Simple.descend_range f _ hs ((f.ker_eq_bot hi).le.trans bot_le)
  constructor
  by_contra h
  have ht : Nat.card f.range < Nat.card J := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
    have e := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr h)
    rwa [Subgroup.card_top] at e
  exact hf (lift_derived p q he (ih' _ ht hd.range q hq))

structure Critical : Prop where
  onto : Function.Surjective p
  primitive : Linear.Primitive J
  perfect : Group.IsPerfect J
  kernel : Subgroup.centralizer (p.ker : Set J) ≤ p.ker
  normal : ∀ N : Subgroup J, N.Normal → Subgroup.centralizer (N : Set J) ≤ p.ker →
    Linear.Irreducible (J.subtype.comp N.subtype)

end Test

end GI.LogSquared.Positions
end


module

public import GITheory.Group.Height.Outer.Orthogonal.Cover.Projective
public import GITheory.Group.Height.Outer.Orthogonal.Cover.Small
public import GITheory.Group.Height.Outer.Orthogonal.Cover.Split
public import GITheory.Group.Height.Outer.Orthogonal.Odd.Projective

@[expose] public section

/-!
# Reduction of projective orthogonal groups to regular charts

A singular polar form leads to the symplectic family or the elementary
size bound. With nondegenerate polar form, the split four-dimensional
case cannot have a nonabelian simple central image. The remaining
large groups admit an exact central cover in the regular chart.
-/

namespace GI.Simple

open GI.Height.OuterBudget.Quad

universe u v

set_option exponentiation.threshold 1024 in
theorem ProjectiveOrthogonal.regular_cases {T : Type u} [Group T] [IsSimpleGroup T]
    [Group.IsPerfect T] (h : ProjectiveOrthogonal.{u,v} T) :
    Nat.card T ≤ 2^1024 ∨ ProjectiveSymplectic.{u,v} T ∨
      ∃ (F Z : Type v) (_ : Field F) (_ : AddCommGroup Z) (_ : Module F Z)
        (_ : Finite F) (_ : Finite Z) (R : QuadraticForm F Z) (q : Omega R →* T),
        Regular R ∧ (16 < Nat.card F ∨ 5 ≤ Module.finrank F Z) ∧
          Function.Surjective q ∧ q.ker = Subgroup.center (Omega R) := by
  obtain ⟨F,V,_,_,_,_,_,Q,hQ,hn,⟨e⟩⟩ := h
  by_cases hd : Q.polarBilin.Nondegenerate
  · obtain ⟨Z,_,_,_,R,q,hr,he,hq,hk⟩ := cover Q hQ hn hd e
    by_cases hs : 16 < Nat.card F ∨ 5 ≤ Module.finrank F Z
    · have hreg : Regular R :=
        ⟨hr,by omega,by omega,fun ht => no_split R hr (by omega) q hq hk.le ht⟩
      exact Or.inr (Or.inr ⟨F,Z,inferInstance,inferInstance,inferInstance,inferInstance,
        inferInstance,R,q,hreg,hs,hq,hk⟩)
    exact Or.inl (small_field Q (by omega) (by omega) e)
  exact (polar_singular Q hQ hn hd e).imp_right Or.inl

end GI.Simple

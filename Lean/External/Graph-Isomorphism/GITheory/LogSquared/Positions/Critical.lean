module

public import GITheory.LogSquared.Positions.DerivedDrop

@[expose] public section

/-!
# Lexicographic induction on the space size and then the group order
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

def CriticalTest (E T : Type) [Field E] [Group T] (n : ℕ) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module E W] [Finite W]
    {L : Subgroup (W ≃ₗ[E] W)} (q : L →* T), Critical q → Sees q n

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem critical_step [Finite V] (p : J →* T) (hp : Function.Surjective p)
    (hi : Linear.Irreducible J.subtype) (base : CriticalTest E T n) (hn : 2 ≤ n)
    (ih : Smaller E T n (Nat.card V)) (ih' : LowerOrder E V T n (Nat.card J)) :
    Sees p n := by
  classical
  by_cases h : ∀ t, 2 ≤ t → IsEmpty (Linear.Blocks J t)
  · have hj : Linear.Primitive J := ⟨hi,h⟩
    by_cases hc : Subgroup.centralizer (p.ker : Set J) ≤ p.ker
    · by_contra hf
      have hn' : 1 ≤ n := by omega
      apply hf
      exact base p ⟨hp,hj,perfect_of_failure p hp hj hn' ih hf ih',hc,
        fun N _ => normal_irreducible p hj hn' ih hf N⟩
    exact pair_sees p hp hc hn
  push Not at h
  obtain ⟨m,hm,⟨B⟩⟩ := h
  by_cases hk : B.perm.ker ≤ p.ker
  · exact permutation_case B p hp hk hn
  obtain ⟨i,hs,hi'⟩ := kernel_case B p (Simple.map_ker_eq_top p hp B.perm hk)
  obtain ⟨q,hq,he⟩ := Simple.descend_range (B.restrict i) _ hs hi'
  exact local_lift B p i q hq he (ih (B.smaller hm i) _ (B.irreducible i hi).range q hq)

theorem of_critical {W : Type} [AddCommGroup W] [Module E W] [Finite W]
    {L : Subgroup (W ≃ₗ[E] W)} (p : L →* T) (hp : Function.Surjective p)
    (hi : Linear.Irreducible L.subtype) (base : CriticalTest E T n) (hn : 2 ≤ n) :
    Sees p n := by
  apply critical_step p hp hi base hn
  · intro U _ _ _ hu K hk q hq
    exact of_critical q hq hk base hn
  · intro K hk hi' q hq
    exact of_critical q hq hi' base hn
termination_by (Nat.card W,Nat.card L)

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem prime_of_critical (base : ∀ (r : ℕ) [Fact r.Prime]
    {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T], CriticalTest (ZMod r) T n)
    (hn : 2 ≤ n) : PrimeTest n := by
  intro r _ T _ _ _ _ _ _ _ J hj p hp
  exact of_critical p hp hj.1 (base r) hn

end Test

end GI.LogSquared.Positions
end


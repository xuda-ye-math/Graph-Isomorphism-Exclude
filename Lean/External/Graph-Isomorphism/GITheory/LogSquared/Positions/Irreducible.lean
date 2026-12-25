module

public import GITheory.LogSquared.Positions.SectionLift

@[expose] public section

/-!
# Reduction of the uniform tuple test to irreducible actions
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V H T : Type} [Field E] [AddCommGroup V] [Module E V] [Group H]
    [Group T] (ρ : LinearRight E H V) (p : H →* T)

def Irreducible : Prop := ∀ U, ρ.Stable U → U = ⊥ ∨ U = ⊤

variable [Finite H] [IsSimpleGroup T] [Group.IsPerfect T] {n : ℕ}

def SimpleTest (E : Type) [Field E] (n : ℕ) : Prop :=
  ∀ {H T V : Type} [Group H] [Finite H] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ρ : LinearRight E H V) (p : H →* T), Function.Surjective p →
    ρ.vectors.toPerm.ker ≤ p.ker → Irreducible ρ → Detect ρ p n

theorem reduce [FiniteDimensional E V] (base : SimpleTest E n)
    (hp : Function.Surjective p) (hk : ρ.vectors.toPerm.ker ≤ p.ker) :
    Detect ρ p n := by
  generalize he : finrank E V = m
  induction m using Nat.strong_induction_on generalizing V with
  | ind m ih =>
    by_cases hi : Irreducible ρ
    · exact base ρ p hp hk hi
    unfold Irreducible at hi
    push Not at hi
    obtain ⟨U,hU,hb,ht⟩ := hi
    rcases survives ρ p U hU hp hk with h|h
    · apply lift_subspace ρ p U hU
      exact ih _ (he ▸ Submodule.finrank_lt ht : finrank E U < m) _ h rfl
    · apply lift_quotient ρ p U hU
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hb
      have hpos : 0 < finrank E U := finrank_pos
      have hsum := U.finrank_quotient_add_finrank
      exact ih (finrank E (V ⧸ U)) (by omega) _ h rfl

theorem of_irreducible [FiniteDimensional E V] (base : SimpleTest E n) :
    TupleTest n E V := by
  intro H T _ _ _ _ _ ρ p hp hk
  exact reduce ρ p base hp fun g hg => hk g ((ker_iff ρ g).mp hg)

end Test

end GI.LogSquared.Positions
end


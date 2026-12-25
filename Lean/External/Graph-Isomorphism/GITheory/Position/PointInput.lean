module

public import GITheory.Group.Simple.ShortPoints
public import GITheory.Group.Simple.DoubleReduction

@[expose] public section

/-!
# A restricted input for position tests

Only faithful doubly transitive permutation groups and simple perfect
quotients occur in the remaining test obligation. Solvability of the
outer automorphism groups is one sufficient condition.
-/

namespace GI.Position

universe u v

def DoubleTest : Prop :=
  ∀ (T : Type u) [Group T] [IsSimpleGroup T] [Group.IsPerfect T],
    RightAction.ShortTest.DoubleCase.{v,u} T

theorem doubleTest_of_outer (h : Simple.OuterSolvable.{v}) : DoubleTest.{u,v} := by
  intro T _ _ _ Y _ H _ _ q hq
  apply RightAction.short_points h _ q hq
  rw [RightAction.toPerm_ofPerm, MonoidHom.ker_eq_bot _ H.subtype_injective]
  exact bot_le

end GI.Position

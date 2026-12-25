module

public import GITheory.Group.Simple.TestBudgetReduction
public import GITheory.Group.Simple.InsertTest

@[expose] public section

/-!
# Short point tests reduce to doubly transitive groups

An orbit reduction at a point stabilizer costs one additional point.
The small-neighbor theorem pays this cost by halving the degree.
Intransitive and imprimitive reductions still have no added points.
-/

namespace GI.RightAction.ShortTest

open GI.Primitive

universe u v w

variable {T : Type w} [Group T]

theorem add_point {G : Type*} [Group G] {X Y : Type*} [Finite X] [Finite Y]
    (ρ : RightAction G X) (x : X) (σ : RightAction (ρ.stabilizer x) Y)
    (p : G →* T) (i : Y → X) (hn : 2 * Nat.card Y ≤ Nat.card X)
    (hi : ∀ g : ρ.stabilizer x, ∀ y, ρ.act (i y) g.val = i y → σ.act y g = y)
    (h : σ.ShortTest (p.comp (ρ.stabilizer x).subtype)) : ρ.ShortTest p :=
  TestBudget.logarithmic.add_point ρ x σ p i hn hi h

variable [IsSimpleGroup T] [Group.IsPerfect T]

def DoubleCase (T : Type w) [Group T] : Prop :=
  ∀ {Y : Type u} [Fintype Y] (H : Subgroup (Equiv.Perm Y)),
    (action H).Primitive → Double H →
      ∀ q : H →* T, Function.Surjective q → (action H).ShortTest q

def MinimalCase (T : Type w) [Group T] : Prop :=
  ∀ {Y : Type u} [Fintype Y] (H : Subgroup (Equiv.Perm Y)),
    (action H).Primitive → Double H →
      ∀ q : H →* T, Function.Surjective q → Smaller.{u,w} T (Nat.card Y) →
        (action H).ShortTest q

theorem minimal_to_double (base : MinimalCase.{u,w} T) : DoubleCase.{u,w} T := by
  intro Y _ H _ _ q hq
  apply TestBudget.logarithmic.reduce_to_minimal base _ q hq
  rw [action,toPerm_ofPerm,MonoidHom.ker_eq_bot _ H.subtype_injective]
  exact bot_le

theorem reduce_to_double_same (base : DoubleCase.{u,w} T)
    {G X : Type u} [Group G] [Finite X] (ρ : RightAction G X)
    (p : G →* T) (hp : Function.Surjective p) (hk : ρ.toPerm.ker ≤ p.ker) :
    ρ.ShortTest p :=
  TestBudget.logarithmic.reduce_to_double base ρ p hp hk

theorem reduce_to_double (base : DoubleCase.{u,w} T)
    {G : Type v} [Group G] {X : Type u} [Finite X] (ρ : RightAction G X)
    (p : G →* T) (hp : Function.Surjective p) (hk : ρ.toPerm.ker ≤ p.ker) :
    ρ.ShortTest p :=
  TestBudget.logarithmic.reduce_to_double base ρ p hp hk

end GI.RightAction.ShortTest

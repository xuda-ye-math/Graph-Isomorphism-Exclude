module

public import GIReduce.LogSquared.Positions.ChartFrames

@[expose] public section

/-!
# Computing the mixed join on an arbitrary subgroup after fixing heavy names
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

attribute [local instance] vectorEq heavyVectors formEq forms pointType
variable [Fintype ι] [DecidableEq S] (hi : Function.Injective η)
    (l : List S) (hl : listGroup l = ⊤) (r : ℕ)

def base := generators (heavy D η fixedNames) (light D η) (domain D η hi) (anchor D)
    (anchor_eq D η hi) (lightOrder D) (suborder_full D _) l hl (roster D η fixedNames) r (level u)
def combined := reduced (heavy D η fixedNames) (light D η) (domain D η hi) (anchor D)
    (anchor_eq D η hi) (lightOrder D) (suborder_full D _) l hl (roster D η fixedNames) r (level u)
def reps := representatives (heavy D η fixedNames) (light D η) (domain D η hi) (anchor D)
    (anchor_eq D η hi) (lightOrder D) (suborder_full D _) l hl (roster D η fixedNames) r (level u)
    (modules D η)

def core := join (heavy D η fixedNames) (light D η) r (level u)

theorem computed :
    listGroup (base D η fixedNames hi l hl r) = core D η fixedNames r ∧
    (base D η fixedNames hi l hl r).length ≤ Nat.card D.lifted.Point ^ 2 := by
  rw [base,Nat.card_eq_fintype_card]
  exact ⟨generated (heavy D η fixedNames) (light D η) (domain D η hi) (anchor D)
    (anchor_eq D η hi) (lightOrder D) (suborder_full D _) l hl (roster D η fixedNames) r (level u),size (heavy D η fixedNames) (light D η) (domain D η hi) (anchor D)
    (anchor_eq D η hi) (lightOrder D) (suborder_full D _) l hl (roster D η fixedNames) r (level u)⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end


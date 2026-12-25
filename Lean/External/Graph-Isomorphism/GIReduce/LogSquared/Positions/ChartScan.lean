module

public import GIReduce.LogSquared.Positions.ChartOutput

@[expose] public section

/-!
# The mixed supplement scan with only the original layout and subgroup data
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

theorem scan_layout (h : LinearLayout A w u r p) (main : CFSG) :
    let J := listGroup (Selection.pick (domain D η hi) l)
    let K := core D η fixedNames r
    let N := Nat.card D.lifted.Point ^ 2
    (listGroup (base D η fixedNames hi l hl r) = K ∧
      (base D η fixedNames hi l hl r).length ≤ N) ∧
    Group.IsSolvable J ∧ (Selection.pick (domain D η hi) l).length ≤ N ∧
    (combined D η fixedNames hi l hl r).length ≤ N ∧
    RightCosets.Output (K ⊔ J) (reps D η fixedNames hi l hl r)
      (combined D η fixedNames hi l hl r) ∧
    (reps D η fixedNames hi l hl r).length ≤ 2^(rate*(LinearLayout.mass A w+u)) := by
  have hr : 1 < r := (by decide : 1 < 3).trans_le h.width
  have hs : 0 < level u := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))
  have he := scan (heavy D η fixedNames) (light D η) (domain D η hi) (anchor D)
    (anchor_eq D η hi) (lightOrder D) (suborder_full D _) l hl (roster D η fixedNames) r (level u)
    (modules D η) main hr hs (width D η fixedNames h) (control D η h.slots)
  refine ⟨computed D η fixedNames hi l hl r,he.1,?_,?_,he.2.2.2.1,
    he.2.2.2.2.trans (Nat.pow_le_pow_right (by decide) (cost D η fixedNames h.slots))⟩
  · rw [Nat.card_eq_fintype_card]
    exact he.2.1
  rw [Nat.card_eq_fintype_card]
  exact he.2.2.1

end Chart

end Mixed
end GI.LogSquared.Positions
end


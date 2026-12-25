module

public import GIReduce.LogSquared.Positions.PrefixSpan

@[expose] public section

/-!
# A light comparison is a mixed child on the projected group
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


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
variable [Fintype ι] {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) {r : ℕ}
    (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤) (h : LinearLayout A w u r p)
    (t : (globalHeavy D).Frame × Option (Heavy A w u))

open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms pointType


open GI.Position.BudgetTest

def question (i : Ticket D R x B) : Child F (remainder D η B) (spaceAt D R x B) :=
  let T := (E B.val).child (Y := side D B) (x := source D R x B.val) rfl
    (commute D R hc B.val) (marked D R x B i.1)
  { B := coefficient D R x E B i.1
    D := {
      action := T.action.comap (outside D η B)
      one := by
        intro v
        change T.action.act (outside D η B 1) v = v
        rw [map_one,T.one]
      commutes := fun g => T.commutes (outside D η B g) }
    source := ((E B.val).lift i.2).val.unop (source D R x B.val)
    target := destination D η R x y z B J q a }

omit [Fintype ι] in
theorem question_exact (i : Ticket D R x B) :
    (question D η R x y E z B J q a hc i).solutions =
      compareAt D η R x y E z B J q a hc i.1 i.2 := rfl

abbrev Requests :=
  ∀ i ∈ queries D R x B l hl, (question D η R x y E z B J q a hc i).Reply

def providedReply (answers : Requests D η R x y E z B J q a hc l hl)
    (i : Ticket D R x B) : Result (remainder D η B) :=
  let _ := frameEq D
  if hi : i ∈ queries D R x B l hl then (answers i hi).answer else none

theorem providedReply_exact (ans : Requests D η R x y E z B J q a hc l hl)
    (i : Ticket D R x B) (hi : i ∈ queries D R x B l hl) :
    answers (providedReply D η R x y E z B J q a hc l hl ans i) =
      compareAt D η R x y E z B J q a hc i.1 i.2 := by
  rw [providedReply,dite_eq_left hi]
  exact (ans i hi).sound

end Chart

end Mixed
end GI.LogSquared.Positions
end


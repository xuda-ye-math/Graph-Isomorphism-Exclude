module

public import GIReduce.Auxiliary.Input
public import GIReduce.Position.Batches.Mixed.Enumeration

@[expose] public section

/-!
# The small-group case of auxiliary transport

Compute the order using the faithful permutation representation.
The regular orbit search then has exactly this much fuel, even when
the representation has many redundant letters.
-/

noncomputable section

namespace GI.Auxiliary

open GI.Position GI.Position.Batches GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

universe u w

variable {F : Type w} {S X : Type} {V C : Type u} [Field F] [Group S]
  [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
  [IsScalarTower F Cᵐᵒᵖ V]

namespace Input

variable (q : Input F S X V C)

def actionOn := RightAction.ofPerm q.action

theorem injective : Function.Injective q.actionOn.toPerm := by
  rw [actionOn,RightAction.toPerm_ofPerm]
  exact q.faithful

variable [Fintype X] [DecidableEq X]

include q in
omit [DecidableEq X] in
theorem finite_group : Finite S := Finite.of_injective _ q.faithful

def count := Sift.order (Sift.tentative q.actionOn q.letters.points
  (Sift.strongList q.actionOn q.letters.points q.gens))

theorem count_eq : q.count = Nat.card S := by
  let : Finite S := q.finite_group
  have h := (Sift.strongList_correct q.actionOn (Sift.isBase_of_faithful _
    q.injective q.letters.points q.letters.full (listGroup q.gens))).2.2.order_eq
  rw [q.top,Subgroup.card_top] at h
  exact h

theorem count_le : q.count ≤ (Fintype.card X).factorial := by
  rw [q.count_eq]
  exact (Nat.card_le_card_of_injective _ q.faithful).trans_eq (by
    rw [Nat.card_perm,Nat.card_eq_fintype_card])

variable [DecidableEq S]

def listing := Mixed.enumerate q.gens q.count

theorem listed (g : S) : g ∈ q.listing :=
  let : Finite S := q.finite_group
  Mixed.enumerate_complete _ q.count q.count_eq.ge q.top g

theorem listing_length : q.listing.length ≤ q.count :=
  let : Finite S := q.finite_group
  (Mixed.enumerate_length q.gens q.count).trans_eq q.count_eq.symm

def member := Sift.fastMember q.actionOn q.letters.points

theorem member_spec : MembershipSpec q.member :=
  Sift.fastMember_correct _ q.injective _ q.letters.full

end Input
end GI.Auxiliary

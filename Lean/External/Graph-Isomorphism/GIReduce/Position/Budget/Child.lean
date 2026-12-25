module

public import GITheory.Position.Batches.Recursive
public import GITheory.Group.Simple.Points
public import GIReduce.Algebra.Finite.Additive
public import GIReduce.Query.Collect

@[expose] public section

/-!
# Recursive vector questions

A question specifies the full complementary action, its coefficient
algebra and the two vectors. A valid reply describes the entire mixed
transporter with a bounded generator list. Such replies exist for all
questions on a finite group, independently of the reduction algorithm.
-/

namespace GI.Position.BudgetTest

open Batches GI.FiniteAlgebra.Transport Module

variable {H : Type*} [Group H]

def Short (a : Option (GeneratorCoset H)) : Prop :=
  ∀ c, a = some c → 2^c.generators.length ≤ Nat.card H

theorem short_answer [Finite H] {A : Set H} (h : TernaryClosed A) :
    ∃ a, answers a = A ∧ Short a := by
  obtain ⟨_ | ⟨K,u⟩,rfl⟩ := (ternary_iff_cosetAnswer A).mp h
  · exact ⟨none,rfl,fun _ h => by contradiction⟩
  obtain ⟨s,hs,hl⟩ := RightAction.exists_short_generators K
  refine ⟨some ⟨s.map K.subtype,u⟩,?_,?_⟩
  · change RightSet (listGroup (s.map K.subtype)) u = RightSet K u
    rw [listGroup_map,hs,Subgroup.map_top,Subgroup.subtype_range]
  · intro c hc
    cases Option.some.inj hc
    rw [List.length_map]
    exact hl.trans (Subgroup.card_le_card_group _)

structure Child (F H V : Type*) [Field F] [Group H] [AddCommGroup V] [Module F V] where
  B : Subalgebra F (RowEnd F V)
  D : Context F H V B
  source : V
  target : V

namespace Child

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (q : Child F H V)

def solutions : Set H := {g | ∃ a, q.D.move g a q.source = q.target}

theorem ternary : TernaryClosed q.solutions := by
  rintro g h k ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩
  obtain ⟨b,hb⟩ := q.D.move_inv h v
  obtain ⟨c,hc⟩ := q.D.move_mul g h⁻¹ u b
  obtain ⟨d,hd⟩ := q.D.move_mul (g*h⁻¹) k c w
  refine ⟨d,?_⟩
  rw [← hd,← hc,← hb,LinearEquiv.trans_apply,LinearEquiv.trans_apply,hu,← hv,
    LinearEquiv.symm_apply_apply,hw,hv]

structure Reply where
  answer : Option (GeneratorCoset H)
  sound : answers answer = q.solutions
  short : Short answer

theorem reply_exists [Finite H] : Nonempty q.Reply := by
  obtain ⟨a,ha,hs⟩ := short_answer q.ternary
  exact ⟨a,ha,hs⟩

end Child
end GI.Position.BudgetTest

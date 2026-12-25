module

public import GIReduce.LogSquared.Positions.OrderTable
public import GIReduce.LogSquared.Positions.StackSolve

@[expose] public section

/-! # Normalize a complete coset answer without extra assumptions -/

noncomputable section
set_option autoImplicit false
namespace GI.Service.Domain.Ordered

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] (D : Domain G X)
variable (s : List G)

open GI.LogSquared.Positions.Mixed GI.FiniteAlgebra.Transport

variable [DecidableEq G]

def normal (a : GeneratorCoset G) : GeneratorCoset G :=
  ⟨D.reduce (table D a.generators),least D a.generators a.rep⟩

theorem normal_solutions (a : GeneratorCoset G) : (normal D a).solutions = a.solutions := by
  unfold normal GeneratorCoset.solutions
  dsimp only
  rw [D.reduce_eq,generated]
  exact (rightSet_eq_of_mem (least_mem D _ _)).symm

theorem normal_eq {a b : GeneratorCoset G} (h : a.solutions = b.solutions) :
    normal D a = normal D b := by
  have e := ((rightSet_eq_iff _ _ _ _).mp h).1
  unfold normal
  rw [table_eq D _ e,least_eq D _ h]

theorem answers_map (a : Option (GeneratorCoset G)) :
    answers (a.map (normal D)) = answers a := by
  cases a with
  | none => rfl
  | some a => exact normal_solutions D a

theorem map_eq {a b : Option (GeneratorCoset G)} (h : answers a = answers b) :
    a.map (normal D) = b.map (normal D) := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have hm : b.rep ∈ answers (some b) := mem_rightSet_self _ _
      rw [← h] at hm
      exact False.elim hm
  | some a =>
    cases b with
    | none =>
      have hm : a.rep ∈ answers (some a) := mem_rightSet_self _ _
      rw [h] at hm
      exact False.elim hm
    | some b => exact congrArg some (normal_eq D (a := a) (b := b) h)

variable [Finite G] {L : Set G}

def reply (r : Stack.Reply L) : Stack.Reply L where
  answer := r.answer.map (normal D)
  sound := (answers_map D _).trans r.sound
  short := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hc
    exact (compressWith_order D.member_iff (table D a.generators)).trans
      (Subgroup.card_le_card_group _)

theorem reply_eq (r t : Stack.Reply L) : (reply D r).answer = (reply D t).answer :=
  map_eq D (r.sound.trans t.sound.symm)

end GI.Service.Domain.Ordered
end

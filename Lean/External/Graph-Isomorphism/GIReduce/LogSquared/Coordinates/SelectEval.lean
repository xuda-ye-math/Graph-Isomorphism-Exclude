module

public import GIReduce.LogSquared.Coordinates.SolveOrder

@[expose] public section

/-! # Selecting on evaluation vectors preserves the exact list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical.Twist.Data Module

namespace Constraints

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [DecidableEq E]
    (s : List V) (fs : List (Dual E V))

theorem eval_pivot (g : Dual E V) :
    pivot (Dual.eval E (Dual E V) g) (s.map (Dual.eval E V)) =
      (pivot g s).map (Dual.eval E V) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have e : Dual.eval E (Dual E V) g (Dual.eval E V x) = g x := rfl
    simp only [pivot,List.map_cons,List.find?_cons,e] at *
    split <;> first | rfl | assumption

omit [DecidableEq E] in
theorem eval_remove (g : Dual E V) (x : V) :
    (s.map (Dual.eval E V)).map
      (removeAt (Dual.eval E (Dual E V) g) (Dual.eval E V x)) =
      (s.map (removeAt g x)).map (Dual.eval E V) := by
  rw [List.map_map,List.map_map]
  apply congrArg (fun f => s.map f)
  funext y
  simp only [Function.comp_apply,removeAt_eq,map_sub,map_smul]
  rfl

theorem eval_select :
    selectForms (s.map (Dual.eval E V)) (fs.map (Dual.eval E (Dual E V))) =
      (selectForms s fs).map (Dual.eval E (Dual E V)) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,selectForms,eval_pivot,selectForms]
    cases pivot f s with
    | none => exact ih s
    | some x =>
      simp only [Option.map_some,List.map_cons,eval_remove,ih]

end Constraints

end GI.LogSquared.Coordinates.Native
end

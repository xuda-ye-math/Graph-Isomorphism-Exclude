module

public import GITheory.LogSquared.Classical.FixedTests
public import GITheory.LogSquared.Classical.PickForms

@[expose] public section

/-! # The same ordered cuts implement both fixed equations and independent row selection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical.Twist.Data Module

namespace Constraints

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [DecidableEq E]
    (s : List V) (fs : List (Dual E V))

theorem solve_append (g : Dual E V) :
    solve s (fs ++ [g]) = cut g (solve s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => exact ih (cut f s)

theorem step (i : Fin fs.length) :
    solve s (fs.take (i.val+1)) = cut (fs.get i) (solve s (fs.take i.val)) := by
  rw [List.take_succ_eq_append_getElem i.isLt,solve_append]
  rfl

def useful (i : Fin fs.length) :=
  (pivot (fs.get i) (solve s (fs.take i.val))).isSome

def picks := ((List.finRange fs.length).filter (useful s fs)).map fs.get

theorem picks_cons (g : Dual E V) :
    picks s (g :: fs) =
      if (pivot g s).isSome then g :: picks (cut g s) fs else picks (cut g s) fs := by
  unfold picks
  change ((List.finRange (fs.length+1)).filter (useful s (g :: fs))).map (g :: fs).get = _
  rw [List.finRange_succ,List.filter_cons,List.filter_map]
  have e : useful s (g :: fs) ∘ Fin.succ = useful (cut g s) fs := by
    funext i
    simp only [Function.comp_apply,useful,Fin.val_succ,List.take_succ_cons,solve]
    rfl
  rw [e]
  have hz : useful s (g :: fs) (0 : Fin (fs.length+1)) = (pivot g s).isSome := rfl
  rw [hz]
  split <;> simp only [List.map_cons,List.map_map] <;> rfl

theorem picks_eq : picks s fs = selectForms s fs := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [picks_cons,selectForms,ih,cut]
    cases pivot f s <;> rfl

end Constraints

end GI.LogSquared.Coordinates.Native
end

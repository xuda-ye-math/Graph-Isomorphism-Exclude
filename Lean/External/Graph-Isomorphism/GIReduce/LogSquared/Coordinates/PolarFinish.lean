module

public import GIReduce.LogSquared.Coordinates.OneOrbit

@[expose] public section

/-! # The first surviving covector suffices for the entire polar output -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module

namespace TensorIndex
variable {E V J : Type} [Field E] [AddCommGroup V] [Module E V] [Group J]
    [DecidableEq (Dual E V)] {forms : List (Dual E (Dual E V))}

def firstSurvivor (s : List (Dual E V)) : Dual E V :=
  (s.find? fun x => decide (x ≠ 0)).getD 0

theorem polarFinish [Nontrivial (Dual E V)] (Q : ProjectiveRight E J V)
    (hf : Spans E forms) (s : List J) (n : ℕ) (l : List (Dual E V))
    (he : FullList (dualAction Q) n (Polar.finish (dualAction Q) n forms s l)) :
    FromSeed Q s (firstSurvivor l) n (dualProducts (Polar.finish (dualAction Q) n forms s l)) := by
  unfold Polar.finish at he ⊢
  unfold firstSurvivor
  cases e : l.find? (fun x => decide (x ≠ 0)) with
  | none =>
    rw [e] at he
    obtain ⟨x,hx,_⟩ := he.spans.nonzero
    simp at hx
  | some x =>
    have hx : x ≠ 0 := of_decide_eq_true (List.find?_some (p := fun y => decide (y ≠ 0)) e)
    rw [e] at he
    have hs := he.size
    dsimp only at hs ⊢
    rw [oneOrbit _ hf _ _ hx] at hs ⊢
    exact ⟨hx,hs,rfl⟩

end TensorIndex
end GI.LogSquared.Coordinates.Native
end

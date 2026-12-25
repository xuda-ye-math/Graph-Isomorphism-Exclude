module

public import Isomorphism.LogSquared.LocalRAM.Policy

@[expose] public section

/-!
# Playing the direct and doubled subtrees under the same policy

On a paired branch we recover the doubled frame from the packed
coset before invoking the late player. The inclusion continues to
refer to the original instance throughout both restricting maps.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

open GI.Faithful
namespace Early

variable {B : α → Policy} {Δ : Formula.Context β} {g : β → α} {y : β → StageInput}

theorem play (rows : RowPlayer Γ B) (late : LatePlayer Γ B)
    (inc : Inclusion Γ Δ g) (vis : Screen Δ y) (hm : ∀ i, 0 < (y i).F.taskMass)
    (fee : β → ℕ) (f : ∀ i, (y i).F.RawServices (y i).ht (y i).hd)
    (s : ∀ i, (y i).F.RawRemaining (y i).ht (y i).hd → Script)
    (ok : ∀ i, ∀ q ∈ (tree (y i) (fee i)).requests (f i),
      q.Good (f i q) ∧ (B (g i)).leg (y i) q (f i q) (s i q)) :
    Plays Δ (fun i => ((tree (y i) (fee i)).requests (f i)).flatMap (s i))
      (fun i => (y i).j.encodeReply ((tree (y i) (fee i)).run (f i))) := by
  refine replay (operations heightOperations) vis.data vis.valid fee f s ?_ ⟨?_,?_⟩
  · have h := late inc vis fee (fun i => direct (y i) (f i)) (fun i => directLog (y i) (s i))
      (fun i q hq => ok i _ (direct_reached (y i) (fee i) (f i) q hq))
    exact h.congr (fun i => (direct_trace (y i) (fee i) (f i) (s i)).symm)
      (fun i => (direct_answer (y i) (fee i) (f i) (s i)).symm)
  · intro δ k w issued hw
    have h := rows (restrict inc k) (vis.reindex k) false w
      (fun i => f (k i) (.rows (w i))) (fun i => s (k i) (.rows (w i))) hw
      (fun i => (ok (k i) _ (row_reached _ _ _ (s (k i)) (w i) (issued i))).2)
    exact h.congr (fun i => (row_trace (y (k i)) (fee (k i)) (f (k i)) (s (k i)) (w i)).symm)
      (fun _ => rfl)
  · intro δ k w z issued packed
    have dbl := (vis.reindex k).double (fun i => hm (k i))
      (fun i => twin (y (k i)) (w i) (z i)) packed
    have h := late (restrict inc k) dbl (fee ∘ k)
      (fun i => copies (y (k i)) (f (k i)) (w i) (z i))
      (fun i => copiesLog (y (k i)) (s (k i)) (w i) (z i))
      (fun i q hq => ok (k i) _ (copy_reached (y (k i)) (fee (k i))
        (f (k i)) (s (k i)) (w i) (z i) (issued i) q hq))
    exact h.congr (fun i => (copy_trace (y (k i)) (fee (k i)) (f (k i)) (s (k i)) (w i) (z i)).symm)
      (fun i => (copy_answer (y (k i)) (fee (k i)) (f (k i)) (s (k i)) (w i) (z i)).symm)

end Early

end GI.LogSquared.Feedback.Pass
end

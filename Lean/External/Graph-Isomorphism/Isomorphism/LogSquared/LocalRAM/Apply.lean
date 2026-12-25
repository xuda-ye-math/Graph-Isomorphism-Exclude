module

public import Isomorphism.LogSquared.LocalRAM.Ports

@[expose] public section

/-!
# Using the three local services on the late path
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

namespace Late

theorem play {B : α → Policy} (rows : RowPlayer Γ B)
    (up : UpperPlayer Γ B) (aff : AffinePlayer Γ B) : LatePlayer Γ B := by
  intro β Δ g inc y vis fee f s ok
  have layer (i) (q : ((y i).stage true).Job) (hq : q ∈ visited (y i) (fee i) (f i) (s i)) :=
    (ok i _ (layer_reached (y i) (fee i) (f i) (s i) hq)).2
  refine replay (operations heightOperations) vis.data vis.valid fee f s vis.lower ?_ ⟨?_,?_⟩ ?_
  · exact up.direct inc y (fun i => f i (.layer .upper)) (fun i => s i (.layer .upper))
      vis.data.measure vis.direct (fun i => layer i .upper List.mem_cons_self)
  · intro δ k w issued hw
    exact rows (restrict inc k) (vis.reindex k) true w
      (fun i => f (k i) (.layer (.rows (w i)))) (fun i => s (k i) (.layer (.rows (w i)))) hw
      (fun i => layer (k i) (.rows (w i)) (issued i))
  · intro δ k w z issued packed
    exact up.paired (restrict inc k) (fun i => y (k i)) w z
      (fun i => f (k i) (.layer (.paired (w i) (z i))))
      (fun i => s (k i) (.layer (.paired (w i) (z i))))
      (vis.data.measure.reindex k)
      ((vis.reindex k).paired (fun i => ((y (k i)).stage true).pack (w i) (z i)) packed)
      (fun i => layer (k i) (.paired (w i) (z i)) (issued i))
  · intro δ k hw
    refine aff (restrict inc k) (vis.reindex k)
      (fun i => ⟨_,_,layer (k i) .upper List.mem_cons_self⟩) (vis.lower.reindex k) (vis.leftover.reindex k)
      (fun i => input (y (k i)) (fee (k i)) (f (k i)))
      (fun i => (y (k i)).F.rawAffineAnswers (y (k i)).ht (y (k i)).hd (f (k i)))
      (fun i q => s (k i) (.affine q)) hw ?_ ?_ ?_
    · intro i
      let u := y (k i)
      apply u.F.latePairs_valid u.ht u.hd (fee (k i))
        (u.F.rawLayerAnswers u.ht u.hd (f (k i)))
      intro q hq
      erw [Frame.latePairs_requests] at hq
      exact (ok (k i) _ (layer_reached u (fee (k i)) (f (k i)) (s (k i)) hq)).1
    · intro i
      let u := y (k i)
      exact u.F.latePairs_short u.ht u.hd (fee (k i))
        (u.F.rawLayerAnswers u.ht u.hd (f (k i)))
    · exact fun i q hq => ok (k i) _
        (affine_reached (y (k i)) (fee (k i)) (f (k i)) (q := q) hq)

end Late

end GI.LogSquared.Feedback.Pass
end

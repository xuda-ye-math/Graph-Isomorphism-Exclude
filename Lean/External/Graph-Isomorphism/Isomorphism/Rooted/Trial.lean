module

public import Isomorphism.Rooted.Loop

@[expose] public section

/-!
# Entering and leaving the layer computation

Loading either adjacency matrix is charged to the trial. The final scan
uses the current vertex numbering to recover the target's original labels
and restores all temporary words, including both adjacency matrices.
-/

namespace GI.Graph.Rooted

open RAM RAM.Rooted Pair Search

variable {n deg w : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n}
    {r t : Rows n} {saved : Bits}

theorem input_left : left (input deg r t saved a b G H) = a.val := by
  change (ones (a.val+1)).length - 1 = _
  rw [ones_length,Nat.add_sub_cancel]

theorem input_right : right (input deg r t saved a b G H) = b.val := by
  change (ones (b.val+1)).length - 1 = _
  rw [ones_length,Nat.add_sub_cancel]

theorem input_turns : turns (input deg r t saved a b G H) = componentSize r a := by
  change Formula.field ((Codec.nat.vector n).put (componentSize r)) (ones (a.val+1)).length = _
  rw [ones_length,Formula.field_vector]

theorem input_release (hd : 40 ≤ deg) :
    ((input deg r t saved a b G H).set 35 []).set 34 [] = entry deg r t saved a b := by
  unfold input
  rw [State.set_set,State.set_eq _ (i := 35) (by simp [entry_35 hd]),
    State.set_set,State.set_eq _ (entry_34 hd)]

namespace Engine

variable (E : Engine deg) (hd : 40 ≤ deg)
    (T : Trial G H a b w (internalDegree r t) (componentSize r a))

include hd

theorem load (hr : Presents r G) (ht : Presents t H) (saved : Bits) :
    RunsTo (.seq GraphControl.Rooted.loadMatrix E.start.code)
      (entry deg r t saved a b)
      ((Checkpoint.seed G H a b T.one).state (input deg r t saved a b G H) (componentSize r a))
      (1+1024*(n+2)^6+E.start.fee (cap n)) := by
  have a₁ := GraphControl.Rooted.loadMatrix_run hd hr ht saved a b
  have a₂ := E.start.execute
    (input_ready (r := r) (t := t) (G := G) (H := H) (a := a) (b := b) (saved := saved) hd)
  simp only [beginTrial,input_order,input_left,input_right,input_view,input_turns] at a₂
  exact a₁.seq a₂

include T in
theorem finish_run (saved : Bits) (z : Checkpoint G H a b w (componentSize r a)) :
    ∃ result : Option (Map G H a b), (result = none ↔ ¬ Nonempty (Map G H a b)) ∧
      RunsTo E.finish.code (z.state (input deg r t saved a b G H) 0)
        ((entry deg r t saved a b).set 0 (wire result)) (E.finish.fee (cap n)) := by
  obtain ⟨result,ok,out⟩ := finish_correct z.valid T.full
  have run := E.finish.execute
    (z.ready (r := r) (t := t) (saved := saved) hd 0 (Nat.zero_le _))
  unfold Checkpoint.state at run
  rw [halt_frame (input_empty hd (by decide)) (input_empty hd (by decide))
    (input_empty hd (by decide)) (input_empty hd (by decide)),input_release hd,input_order,
    input_left,input_view,out] at run
  exact ⟨result,ok,run⟩

end Engine
end GI.Graph.Rooted

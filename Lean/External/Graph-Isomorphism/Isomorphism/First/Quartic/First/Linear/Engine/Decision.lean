module

public import Isomorphism.First.Quartic.First.Linear.Engine.Position
public import Isomorphism.First.Quartic.Ordinary.Slices.Result
public import Isomorphism.First.Quartic.Ordinary.Order.Width
public import Isomorphism.First.Quartic.Ordinary.Listed.Step
public import Isomorphism.First.Quartic.Ordinary.Affine.Step

@[expose] public section

/-!
# Running the ordered tests at a chain position

The first comparison detects the target. A strict inclusion gives a
selected quotient. Its width takes priority over its solvability. In
the two moving branches the pair program uses the agreement invariant
of the selected upper slice.
-/

namespace GI.Quartic.Large.Linear.Engine.Position

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.RAM.First.Image GI.Faithful GI.Faithful.Layer
open GI.RAM.First.Quartic.Inflation.Solvable (Solver)

variable {α : Type} {Γ : Context α} {p : α → Position phase}

abbrev upper (a : Position phase) (ho : ¬ a.target.group ≤ a.here.group) :=
  (a.q.pick ho).node.upper

variable (h : Ready Γ p)
  (ho : ∀ i, ¬ (p i).target.group ≤ (p i).here.group)
  (hu : At Γ (fun i => (p i).x) (fun i => (p i).upper (ho i)))

include h

theorem agree_upper {U : ∀ i, (p i).x.Slice} (he : ∀ i, (p i).next = U i) :
    ∀ i a, (p i).z.answer = some a → (p i).x.t.agrees (U i) a := by
  intro i a ha
  rw [← he i]
  exact h.agrees i a ha

section
include hu

theorem list_case (hw : ∀ i, (p i).here.width ((p i).upper (ho i)) ≤ (p i).x.threshold phase) :
    Output Γ p := by
  have hc (i) := Cursor.listed (h.built i) (ho i) (hw i)
  have he (i) : (p i).next = (p i).upper (ho i) := (hc i).1
  have ans := Listed.step h.sample h.here hu h.reply
    (fun i => ((p i).q.pick (ho i)).node.strict.le) hw (agree_upper h he)
  exact advance hu ans he (fun i => (hc i).2 _)

variable (hw : ∀ i, ¬ (p i).here.width ((p i).upper (ho i)) ≤ (p i).x.threshold phase)
include hw

theorem affine_case (solve : Solver)
    (hs : ∀ i, SolvableSection (p i).here.group ((p i).upper (ho i)).group) :
    Output Γ p := by
  have hc (i) := Cursor.linear (h.built i) (ho i) (hw i) (hs i)
  have he (i) : (p i).next = (p i).upper (ho i) := (hc i).1
  have hv (i) := (p i).here.vector_of_classified _
    ((p i).q.pick (ho i)).node.strict ((p i).q.pick (ho i)).node.classified (hs i)
  have ans := Affine.from_agreement solve h.sample h.here hu h.reply
    (fun i => ((p i).q.pick (ho i)).node.strict.le) hs hv (agree_upper h he)
  exact advance hu ans he (fun i => (hc i).2 _)

theorem wide_case (solve : Solver)
    (hs : Num Γ (fun i => bit (SolvableSection (p i).here.group ((p i).upper (ho i)).group))) :
    Output Γ p := by
  apply branch hs
  · exact affine_case (h.pull _) (fun i => ho i.val) (Word.reindex hu _)
      (fun i => hw i.val) solve (fun i => i.property)
  · exact idle (h.pull _) (fun i =>
      Cursor.stopped (h.built i.val) (ho i.val) (hw i.val) i.property)

end

include ho in
theorem strict_case (solve : Solver) : Output Γ p := by
  obtain ⟨u,s⟩ := Slices.selected h.sample h.here h.target
    (fun i => lt_of_le_not_ge (p i).q.bound (ho i))
  have w := Order.width h.sample h.here u (fun i => ((p i).q.pick (ho i)).node.strict.le)
  apply branch w.2
  · exact list_case (h.pull _) (fun i => ho i.val) (Word.reindex u _) (fun i => i.property)
  · exact wide_case (h.pull _) (fun i => ho i.val) (Word.reindex u _)
      (fun i => i.property) solve (s.reindex _)

theorem choose (solve : Solver) : Output Γ p := by
  apply branch (Slices.included h.sample h.target h.here)
  · exact idle (h.pull _) (fun i => Cursor.done (h.built i.val) i.property)
  · exact strict_case (h.pull _) (fun i => i.property) solve

end GI.Quartic.Large.Linear.Engine.Position

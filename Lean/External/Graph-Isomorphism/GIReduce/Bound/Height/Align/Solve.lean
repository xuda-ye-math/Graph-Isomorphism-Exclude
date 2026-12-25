module

public import GIReduce.Bound.Height.Align.Requests

@[expose] public section

/-!
# One layer as a finite dialogue

The layer first asks for the common quotient. With no positions it
returns the lifted correlation immediately. Otherwise it asks for the
row intersection, and only a successful row answer triggers a second
upper intersection. All successful paths return original pairs.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Faithful.Layer GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (fee : ℕ) (w : GeneratorCoset (j.cover.group × j.cover.group))

abbrev Dialogue := Query (fun q : s.Job => q.Reply) (PairedAnswer j)

def finish : Answer (s.G w × s.G w) → s.Dialogue
  | none => .done none
  | some z => .charge fee (.ask (.paired w z) fun r =>
      .charge fee (.done (s.output w z r)))

noncomputable def displayStep : s.Dialogue :=
  if F.positionCount b = 0 then .done (F.skipPairs w)
  else .ask (.rows w) (s.finish fee w)

noncomputable def respond : s.upper.Reply → s.Dialogue
  | none => .done none
  | some z => .charge fee (s.displayStep fee (s.slice.correlation z))

noncomputable def solve : s.Dialogue := .charge fee (.ask .upper (s.respond fee))

variable (f : ∀ q : s.Job, q.Reply) (R : Slice j.base) (hr : s.Remainder R)

include hr

theorem finish_exact (hw : w.solutions = pairedSet s.slice.pairMap j.left.solutions j.right.solutions)
    (z : Answer (s.G w × s.G w)) (hz : values z = s.goal w)
    (hf : ∀ q ∈ (s.finish fee w z).requests f, q.Good (f q)) :
    values ((s.finish fee w z).run f) = pairedSet R.pairMap j.left.solutions j.right.solutions := by
  cases z with
  | none => exact s.goal_empty w R hw hr hz.symm
  | some z =>
    exact s.output_exact w R hw hr z (f (.paired w z)) hz
      (hf (.paired w z) (by simp [finish,Query.requests]))

theorem displayStep_exact
    (hw : w.solutions = pairedSet s.slice.pairMap j.left.solutions j.right.solutions)
    (hf : ∀ q ∈ (s.displayStep fee w).requests f, q.Good (f q)) :
    values ((s.displayStep fee w).run f) = pairedSet R.pairMap j.left.solutions j.right.solutions := by
  by_cases he : F.positionCount b = 0
  · rw [displayStep,ite_eq_left he]
    exact s.skip_exact w R hw hr he
  simp only [displayStep,he,↓reduceIte,Query.requests,List.mem_cons] at hf ⊢
  exact s.finish_exact fee w f R hr hw (f (.rows w)) (hf _ (.inl rfl))
    (fun q hq => hf q (.inr hq))

theorem respond_exact (z : s.upper.Reply) (hz : s.upper.Good z)
    (hf : ∀ q ∈ (s.respond fee z).requests f, q.Good (f q)) :
    values ((s.respond fee z).run f) = pairedSet R.pairMap j.left.solutions j.right.solutions := by
  cases z with
  | none => exact s.upper_none R hr hz
  | some z =>
    exact s.displayStep_exact fee _ f R hr (s.slice.correlation_exact s.full z hz) hf

theorem solve_exact (hf : ∀ q ∈ (s.solve fee).requests f, q.Good (f q)) :
    values ((s.solve fee).run f) = pairedSet R.pairMap j.left.solutions j.right.solutions := by
  simp only [solve,Query.requests,List.mem_cons] at hf
  exact s.respond_exact fee f R hr (f .upper) (hf _ (.inl rfl)) (fun q hq => hf q (.inr hq))

end GI.Faithful.Ordinary.Frame.Stage

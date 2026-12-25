module

public import GIReduce.Bound.Height.Align.Solve

@[expose] public section

/-!
# Contracts for arbitrary reply traces

At most two upper intersections and one row problem can occur.
The fee is charged at most four times. Every resulting generator
list is bounded by the square of the two-copy degree. The bounds
do not require a single answer to be correct.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (fee : ℕ) (w : GeneratorCoset (j.cover.group × j.cover.group))
    (f : ∀ q : s.Job, q.Reply)

def Shape (l : List s.Job) : Prop :=
  l = [.upper] ∨ ∃ w, l = [.upper,.rows w] ∨ ∃ z, l = [.upper,.rows w,.paired w z]

theorem finish_bound (z : Answer (s.G w × s.G w)) :
    Tables.Compact (j.degree+j.degree) ((s.finish fee w z).run f) ∧
    (s.finish fee w z).localCost f ≤ 2*fee ∧
    s.Shape (.upper :: .rows w :: (s.finish fee w z).requests f) := by
  cases z with
  | none =>
    exact ⟨fun _ he => by contradiction, Nat.zero_le _, .inr ⟨w,.inl rfl⟩⟩
  | some z =>
    exact ⟨s.output_short w z _,by simp [finish,Query.localCost,two_mul],
      .inr ⟨w,.inr ⟨z,rfl⟩⟩⟩

theorem displayStep_bound :
    Tables.Compact (j.degree+j.degree) ((s.displayStep fee w).run f) ∧
    (s.displayStep fee w).localCost f ≤ 2*fee ∧
    s.Shape (.upper :: (s.displayStep fee w).requests f) := by
  unfold displayStep
  split
  · exact ⟨F.skipPairs_short w,Nat.zero_le _,.inl rfl⟩
  exact s.finish_bound fee w f _

theorem respond_bound (z : s.upper.Reply) :
    Tables.Compact (j.degree+j.degree) ((s.respond fee z).run f) ∧
    (s.respond fee z).localCost f ≤ 3*fee ∧
    s.Shape (.upper :: (s.respond fee z).requests f) := by
  cases z with
  | none => exact ⟨fun _ he => by contradiction,Nat.zero_le _,.inl rfl⟩
  | some z =>
    obtain ⟨hc,hp,hr⟩ := s.displayStep_bound fee (s.slice.correlation z) f
    exact ⟨hc,by simp only [respond,Query.localCost]; omega,hr⟩

theorem solve_short : Tables.Compact (j.degree+j.degree) ((s.solve fee).run f) :=
  (s.respond_bound fee f (f .upper)).1

theorem solve_shape : s.Shape ((s.solve fee).requests f) :=
  (s.respond_bound fee f (f .upper)).2.2

theorem solve_price :
    (s.solve fee).localCost f ≤ 4*fee ∧
    (((s.solve fee).requests f).map Job.upperCount).sum ≤ 2 ∧
    (((s.solve fee).requests f).map Job.rowCount).sum ≤ 1 ∧
    ((s.solve fee).requests f).length ≤ 3 := by
  constructor
  · have h := (s.respond_bound fee f (f .upper)).2.1
    simp only [solve,Query.localCost]
    omega
  rcases s.solve_shape fee f with h | ⟨w,h | ⟨z,h⟩⟩ <;>
    simp [h,Job.upperCount,Job.rowCount]

end GI.Faithful.Ordinary.Frame.Stage

module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Embedding

@[expose] public section

/-!
# Decoding an ambient projected reply

Both presentations have the same degree. Truncating at the common
reply bound is invisible on valid answers and limits the number of
paired lifts on every trace, including traces with invalid answers.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables

variable {G H L : Type} [Group G] [Group H] [Group L] {k s : ℕ}
    (R : Numbered k s G) (T : Numbered k s H) (i : G →* H)
    (w : Tables.Question k G)

def width (s : ℕ) (w : Tables.Question k G) :=
  w.problem.q + w.problem.q * (s + w.extra.degree)

def recover (z : (rebase i w).Reply) : w.Reply :=
  z.map fun a => ⟨(a.generators.take (width s w ^ 2)).map (read R T i w), read R T i w a.rep⟩

theorem compact (z : (rebase i w).Reply) :
    Compact (width s w) (recover R T i w z) := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [List.length_map, List.length_take]
  exact min_le_left _ _

theorem recover_exact (hi : Function.Injective i) (z : (rebase i w).Reply)
    (hz : Compact (width s w) z)
    (ha : (GeneratorCoset.interpret z).solutions ⊆ Set.range (send i w)) :
    (GeneratorCoset.interpret (recover R T i w z)).solutions =
      (send i w) ⁻¹' (GeneratorCoset.interpret z).solutions := by
  cases z with
  | none => rfl
  | some a =>
    have he : recover R T i w (some a) = some (a.lift (read R T i w) []) := by
      simp only [recover, Option.map_some, List.take_of_length_le (hz a rfl),
        GeneratorCoset.lift, List.append_nil]
    rw [he]
    apply GeneratorCoset.lift_correct _ _ _ a _ _ ha
    · rw [(send i w).ker_eq_bot (inverse_wreath R T i w hi).injective]
      simp [listGroup]
    · rintro _ ⟨y,rfl⟩
      rw [inverse_wreath R T i w hi y]

theorem recover_projected (μ : H →* L) (hi : Function.Injective i) (hf : μ.ker ≤ i.range)
    (z : (rebase i w).Reply) (hz : Projected s μ (rebase i w) z) :
    Projected s (μ.comp i) w (recover R T i w z) := by
  refine ⟨?_, compact R T i w z⟩
  rw [recover_exact R T i w hi z hz.2 (inside i μ w hf z hz), hz.1]
  change _ ⁻¹' (_ ⁻¹' (((w.problem.left.project (send i w)).project
      (projection μ (rebase i w))).solutions ∩ ((w.problem.right.project (send i w)).project
      (projection μ (rebase i w))).solutions)) = _
  rw [project, project]
  rfl

end GI.Vector.Homogeneous.Terminal.Lift

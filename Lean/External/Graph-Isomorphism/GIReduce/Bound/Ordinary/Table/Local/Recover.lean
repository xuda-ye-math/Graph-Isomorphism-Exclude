module

public import GIReduce.Bound.Ordinary.Table.Local.Embed

@[expose] public section

/-!
# Pulling a short answer back to the table group

Projection of an intersection under an embedding leaves the answer
inside its image. This justifies using a simultaneous lift on each
generator and on the representative. The final compression uses the
original numbered action and its original reply length bound.
-/

namespace GI.Faithful.Ordinary.Table.Local.Split

open GI.Tables

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G} (S : Split R)
    (w : Tables.Question d G)

def pull (a : (S.rebase w).Reply) : w.Reply :=
  a.map (GeneratorCoset.lift (S.read w) [])

theorem pull_exact (a : (S.rebase w).Reply)
    (ha : (GeneratorCoset.interpret a).solutions ⊆ Set.range (S.send w)) :
    (GeneratorCoset.interpret (S.pull w a)).solutions =
      (S.send w) ⁻¹' (GeneratorCoset.interpret a).solutions := by
  cases a with
  | none => rfl
  | some z =>
    apply GeneratorCoset.lift_correct _ _ _ z _ _ ha
    · rw [(S.send w).ker_eq_bot (S.inverse_wreath w).injective]
      simp [listGroup]
    · rintro _ ⟨y,rfl⟩
      rw [S.inverse_wreath w y]

def recover (z : (S.request w).Reply) : w.Reply :=
  shrink (w.problem.group (addAuxiliary R w.extra))
    (S.pull w (Table.recover S.head (S.rebase w) z))

theorem recover_good (z : (S.request w).Reply) (hz : (S.request w).Good z) :
    w.Good s (S.recover w z) := by
  let a := Table.recover S.head (S.rebase w) z
  have he : (GeneratorCoset.interpret a).solutions =
      (w.problem.left.project (S.send w)).solutions ∩
      (w.problem.right.project (S.send w)).solutions :=
    (Table.recover_good S.head (S.rebase w) z hz).1
  rw [GeneratorCoset.project_correct, GeneratorCoset.project_correct,
    ← Set.image_inter (S.inverse_wreath w).injective] at he
  refine ⟨(shrink_exact _ (S.pull w a)).trans ?_, shrink_compact _ _⟩
  rw [S.pull_exact w a (he.le.trans (Set.image_subset_range _ _)), he,
    Set.preimage_image_eq _ (S.inverse_wreath w).injective]

end GI.Faithful.Ordinary.Table.Local.Split

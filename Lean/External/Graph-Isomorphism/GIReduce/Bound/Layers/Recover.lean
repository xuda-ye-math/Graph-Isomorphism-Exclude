module

public import GIReduce.Bound.Layers.Question

@[expose] public section

/-!
# Recovering the matched coset at the terminal slice

The quotient answer supplies simultaneous lifts. Paired sifting
selects those lifts inside the original subgroups and restores both
kernels. Only one such lift is needed for the entire sequence.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer GI.Tables GI.FiniteAlgebra.Transport

variable {d : ℕ} (t : TopQuestion d) (B : Slice t.J)

structure AtSlice where
  data : t.Pairs
  exact : ∀ z : t.Source × t.Source, z ∈ answers data.answer ↔
    z.1 ∈ t.left.solutions ∧ z.2 ∈ t.right.solutions ∧ t.quotient B z.1 = t.quotient B z.2

variable (h : t.J.cover.denominator ≤ B.group) {r : (t.segment B h).Reply}

def recoverAt (r : (t.segment B h).Reply) : t.Pairs :=
  ⟨r.map (Adjust.liftPair (t.relations B) t.left t.right
    (RightAction.ofPerm t.faithful) (List.finRange t.points)),0⟩

theorem recoverAt_exact (hr : (t.segment B h).Exact r) :
    answers (t.recoverAt B h r).answer =
      pairedSet (t.quotient B) t.left.solutions t.right.solutions := by
  cases r with
  | none => exact (Adjust.no_pair _ _ (t.relations_exact B) t.left t.right
      (t.quotient_surjective B) hr.symm).symm
  | some z =>
    exact Adjust.liftPair_exact _ _ (t.relations_exact B) t.left t.right
      (RightAction.ofPerm t.faithful) (List.finRange t.points)
      (by rw [RightAction.toPerm_ofPerm]; exact t.faithful_injective) List.mem_finRange z
      (Adjust.project_exact _ _ (t.relations_exact B) _ _ (t.quotient_surjective B) z hr)

def initial (hr : (t.segment B h).Exact r) : t.AtSlice B where
  data := t.recoverAt B h r
  exact := by
    intro z
    rw [t.recoverAt_exact B h hr]
    rfl

theorem initial_length (hr : (t.segment B h).Good r)
    {p : GeneratorCoset (t.Source × t.Source)} (hp : (t.initial B h hr.1).data.answer = some p) :
    p.generators.length ≤ t.measure ^ 108 := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hp
  have hu := Adjust.liftPair_length (t.relations B) t.left t.right
    (RightAction.ofPerm t.faithful) (List.finRange t.points)
    (by rw [RightAction.toPerm_ofPerm]; exact t.faithful_injective) List.mem_finRange z
  rw [List.length_finRange,Fintype.card_fin] at hu
  apply hu.trans
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have hq := Size.add h₂ t.points_bound t.points_bound
  have hgen := (hr.2 z hz).trans (Nat.pow_le_pow_left (t.segment_measure B h) 4)
  rw [← pow_mul] at hgen
  have hl := t.lists_le
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂
    (Size.plus h₂ hgen (Size.one (by omega))) (Size.one (by omega)))
    (Size.mul (Size.one h₂) (t.relations_bound B)))
    (Size.mul (Size.one h₂) (Size.mul hq hq))

variable {t} {B}

theorem AtSlice.finish (z : t.AtSlice (.start t.J)) :
    t.Good (t.finishPairs z.data) := by
  refine ⟨?_,fun _ he => t.finish_short _ he⟩
  change answers (t.finishPairs z.data) = _
  rw [finish_exact,← t.projection]
  apply congrArg
  ext y
  rw [z.exact,t.tested_iff]
  rfl

end GI.Faithful.TopQuestion

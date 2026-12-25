module

public import GIMachine.First.Affine.Chart.Seed.Stages
public import GITheory.Bound.Small.OneSide

@[expose] public section

/-!
# Exact agreement between early stopping and capped traversal

A stable breadth-first stage is a fixed point, including its list order.
If a stage exceeds the cap, all later lists have length above the cap.
Thus one fixed traversal returns the same representatives as the search
which stops at the first failure or the first stable list.
-/

namespace GI.RAM.QuarticProjection

open GI.Sift GI.Faithful GI.Tables
open First.Affine.Chart.Seed (limited limited_ne limited_eq)

variable {G X : Type} [Group G] [DecidableEq X] (ρ : RightAction G X) (x : X) (s : List G)

private theorem stable {m : ℕ}
    (h : (stages ρ x s (m+1)).length ≤ (stages ρ x s m).length) (i : ℕ) :
    stages ρ x s (m+i) = stages ρ x s m := by
  have e := ((stages_extend ρ x s (Nat.le_succ m)).sublist.eq_of_length_le h).symm
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.add_succ, Sift.stages, ih]
    exact e

private theorem search_eq (c m f : ℕ) (hb : (stages ρ x s m).length ≤ c)
    (hf : c < f + (stages ρ x s m).length) :
    Bounded.search ρ x s c f (stages ρ x s m) =
      if (stages ρ x s (m+f)).length ≤ c then some (stages ρ x s (m+f)) else none := by
  induction f generalizing m with
  | zero => omega
  | succ f ih =>
    rw [Bounded.search]
    change (if (stages ρ x s (m+1)).length ≤ (stages ρ x s m).length then
        some (stages ρ x s m) else if (stages ρ x s (m+1)).length ≤ c then
        Bounded.search ρ x s c f (stages ρ x s (m+1)) else none) = _
    split
    · rw [stable ρ x s ‹_› (f+1), ite_eq_left hb]
    rw [show m+(f+1) = m+1+f by omega]
    split
    · exact ih (m+1) ‹_› (by omega)
    have le := (stages_extend ρ x s (Nat.le_add_right (m+1) f)).length_le
    rw [ite_eq_right (by omega : ¬(stages ρ x s (m+1+f)).length ≤ c)]

theorem representatives (c : ℕ) :
    let l := limited ρ x s c c
    Bounded.representatives ρ x s c = if l.length = 0 then none else some l := by
  by_cases h : c = 0
  · subst c
    rfl
  have e := search_eq ρ x s c 0 c (by simp [Sift.stages]; omega) (by simp [Sift.stages])
  rw [Nat.zero_add] at e
  change Bounded.representatives ρ x s c = _ at e
  dsimp only
  by_cases hs : (stages ρ x s c).length ≤ c
  · rw [ite_eq_right ((limited_ne ρ x s c c).mpr hs), limited_eq ρ x s c c hs]
    exact e.trans (ite_eq_left hs)
  · have empty : (limited ρ x s c c).length = 0 :=
      not_not.mp (mt (limited_ne ρ x s c c).mp hs)
    rw [ite_eq_left empty]
    exact e.trans (ite_eq_right hs)

theorem scan_eq (a b : GeneratorCoset G) [DecidablePred (· ∈ Relative.subgroup b)] (c : ℕ) :
    let l := limited (Relative.action (Relative.subgroup b))
      (Relative.origin (Relative.subgroup b)) a.generators c c
    Relative.scan a b c = if l.length = 0 then none else some (Relative.finish a b l) := by
  dsimp only [Relative.scan]
  rw [representatives]
  split <;> rfl

end GI.RAM.QuarticProjection

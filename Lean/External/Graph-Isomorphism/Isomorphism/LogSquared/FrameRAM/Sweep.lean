module

public import Isomorphism.LogSquared.FrameRAM.BarrierStep

@[expose] public section

/-! # Sweep the batches by refining a single necessary coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open Support GI.Tables.Subset
variable (v : Node)

abbrev Answer := Option (GeneratorCoset v.H)
abbrev sweepShort (r : v.Answer) := (Solvable.generators r).length ≤ v.degree*v.degree

structure Screen (B : Finset v.v.P.I) where
  advance : v.Answer → v.Answer
  narrows : ∀ r, answers (advance r) ⊆ answers r
  retains : ∀ r, v.solutions ⊆ answers r → v.solutions ⊆ answers (advance r)
  checks : ∀ r, v.Restricts B (answers (advance r))
  bound : ∀ r, v.sweepShort (advance r)

variable {v} {l : List v.v.P.I} {k : ℕ}
    (c : ∀ j, v.Screen (v.batch l k j))

def sweep : ℕ → v.Answer
  | 0 => whole v.seeds
  | n+1 => if h : n < (words l.length k).length then
      (c ⟨n,h⟩).advance (sweep n) else sweep n

theorem sweep_next (j : Fin (words l.length k).length) :
    sweep c (j.val+1) = (c j).advance (sweep c j.val) := by
  rw [sweep,dite_eq_left j.isLt]

theorem sweep_keeps (n : ℕ) : v.solutions ⊆ answers (sweep c n) := by
  induction n with
  | zero => rw [sweep,whole_correct v.seed_top];exact Set.subset_univ _
  | succ n ih =>
    rw [sweep]
    split
    · exact Screen.retains _ _ ih
    exact ih

theorem sweep_checks (j : Fin (words l.length k).length) (n : ℕ) (hj : j.val < n) :
    v.Restricts (v.batch l k j) (answers (sweep c n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [sweep]
      split
      · exact (ih h).mono (Screen.narrows _ _)
      exact ih h
    rw [sweep_next]
    exact (c j).checks _

theorem sweep_space (n : ℕ) :
    (Solvable.generators (sweep c n)).length ≤ v.seeds.length + v.degree*v.degree := by
  induction n with
  | zero => exact Nat.le_add_right _ _
  | succ n ih =>
    rw [sweep]
    split
    · exact (Screen.bound _ _).trans (Nat.le_add_left _ _)
    exact ih

abbrev swept := sweep c (words l.length k).length

theorem sweep_safe (full : ∀ i, i ∈ l) (hk : k = 4*v.z.t)
    (b : GeneratorCoset v.H) (hb : swept c = some b) : v.safe b := by
  apply v.safe_of_batches l full k hk
  intro j
  have h := sweep_checks c j _ j.isLt
  rw [show sweep c (words l.length k).length = some b from hb] at h
  exact h

end Node

end GI.LogSquared.FrameRAM
end

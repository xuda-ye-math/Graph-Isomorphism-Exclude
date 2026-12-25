module

public import GIReduce.Algebra.Finite.Cost.Selector.Pass

@[expose] public section

/-!
# Closing the relation for one proposed merger
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Partition

open PermutationProgram

variable {G X : Type*} (xs : List X) (s : List G)

def loop (step : List (X × X) → Plan G X (List (X × X))) (l : List (X × X)) :
    ℕ → Plan G X (List (X × X))
  | 0 => .done l
  | i+1 => (loop step l i).bind step

def close [Fintype X] (l : List (X × X)) :=
  loop (pass xs s) l (Fintype.card (X × X))

def closeUnits (b g : ℕ) := b*b*passUnits b g

variable [Group G] [DecidableEq G] [DecidableEq X] [Fintype X] (ρ : RightAction G X)
    {b g : ℕ} (hb : xs.length ≤ b) (hg : s.length ≤ g)
    (hx : ∀ x, x ∈ xs)

def repeatPass (l : List (X × X)) : ℕ → List (X × X)
  | 0 => l
  | i+1 => applyPass xs s ρ (repeatPass l i)

def closed (l : List (X × X)) := repeatPass xs s ρ l (Fintype.card (X × X))

include hx hb in
omit [Group G] [DecidableEq G] [DecidableEq X] in
theorem rounds_le : Fintype.card (X × X) ≤ b*b := by
  have h : Function.Surjective xs.get := fun x => List.mem_iff_get.mp (hx x)
  have hi := Fintype.card_le_of_surjective xs.get h
  rw [Fintype.card_fin] at hi
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (hi.trans hb) (hi.trans hb)

include hx in
omit [DecidableEq G] in
theorem close_set (l : List (X × X)) :
    (closed xs s ρ l).toFinset = Blocks.close ρ xs s l.toFinset := by
  unfold closed Blocks.close
  induction Fintype.card (X × X) with
  | zero => rfl
  | succ i ih => rw [repeatPass,pass_set xs s ρ hx,Blocks.rounds,ih]

include hb in
omit [DecidableEq G] in
theorem close_length [Nonempty X] (l : List (X × X)) :
    (closed xs s ρ l).length ≤ b*b := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := X × X)).ne'
  rw [closed,hi,repeatPass]
  exact pass_length xs s ρ hb _

include hb hg in
theorem loop_spec (l : List (X × X)) (hl : l.length ≤ b*b+1) (n : ℕ) :
    Computes ρ (loop (pass xs s) l n) (repeatPass xs s ρ l n) (n*passUnits b g) := by
  induction n with
  | zero => exact Computes.ret _ _ _
  | succ i ih =>
    rw [loop,repeatPass,Nat.succ_mul]
    refine ih.bind (pass_spec xs s ρ hb hg _ ?_)
    cases i
    · exact hl
    · rw [repeatPass]
      exact Nat.le_succ_of_le (pass_length xs s ρ hb _)

include hx hb hg in
theorem close_spec (l : List (X × X)) (hl : l.length ≤ b*b+1) :
    Computes ρ (close xs s l) (closed xs s ρ l) (closeUnits b g) :=
  (loop_spec xs s ρ hb hg l hl _).relax (Nat.mul_le_mul_right _ (rounds_le xs hb hx))

end GI.FiniteAlgebra.Dispatch.Cost.Partition

module

public import GIReduce.Algebra.Finite.Cost.Selector.Trial

@[expose] public section

/-!
# Bounded computation of a maximal proper block system

The sequence of merged pair lists represents exactly the finite
relations in the original search, including its order of candidate
tests. One extra closure is paid when a candidate is accepted.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Partition

open PermutationProgram

variable {G X : Type*} (xs : List X) (s : List G) [Fintype X]

def merge (l : List (X × X)) : Plan G X (List (X × X)) :=
  (choose xs s l).bind fun z => match z with
  | none => .done l
  | some t => close xs s (t::l)

def program : Plan G X (List (X × X)) :=
  (close xs s []).bind fun l => loop (merge xs s) l (Fintype.card (X × X))

def mergeUnits (b g : ℕ) := b*b*trialUnits b g + closeUnits b g
def units (b g : ℕ) := closeUnits b g + b*b*mergeUnits b g

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    {b g : ℕ} (hb : xs.length ≤ b) (hg : s.length ≤ g) (hx : ∀ x, x ∈ xs)

def next (l : List (X × X)) : List (X × X) :=
  match Blocks.pick ρ xs s l.toFinset with
  | none => l
  | some t => closed xs s ρ (t::l)

def run : ℕ → List (X × X)
  | 0 => closed xs s ρ []
  | i+1 => next xs s ρ (run i)

def computed := run xs s ρ (Fintype.card (X × X))

include hx in
omit [DecidableEq G] in
theorem computed_set :
    (computed xs s ρ).toFinset = Blocks.search ρ xs s := by
  unfold computed Blocks.search
  induction Fintype.card (X × X) with
  | zero => rw [run,close_set xs s ρ hx,List.toFinset_nil,Blocks.rounds]
  | succ i ih =>
    rw [run,next,Blocks.rounds,Blocks.merge,← ih]
    cases Blocks.pick ρ xs s (run xs s ρ i).toFinset with
    | none => rfl
    | some z => rw [close_set xs s ρ hx,List.toFinset_cons]

variable [Nonempty X]

include hb in
omit [DecidableEq G] in
theorem run_length (i : ℕ) : (run xs s ρ i).length ≤ b*b := by
  induction i with
  | zero => exact close_length xs s ρ hb _
  | succ i ih =>
    rw [run,next]
    split
    · exact ih
    · exact close_length xs s ρ hb _

include hb hx hg

theorem merge_spec (l : List (X × X)) (hl : l.length ≤ b*b) :
    Computes ρ (merge xs s l) (next xs s ρ l) (mergeUnits b g) := by
  refine (choose_spec xs s ρ hb hg hx l hl).bind ?_
  unfold next
  cases Blocks.pick ρ xs s l.toFinset with
  | none => exact Computes.ret _ _ _
  | some z => exact close_spec xs s ρ hb hg hx _ (Nat.succ_le_succ hl)

theorem run_spec (n : ℕ) :
    Computes ρ (loop (merge xs s) (closed xs s ρ []) n)
      (run xs s ρ n) (n*mergeUnits b g) := by
  induction n with
  | zero => exact Computes.ret _ _ _
  | succ n ih =>
    rw [loop,run,Nat.succ_mul]
    refine ih.bind ?_
    exact merge_spec xs s ρ hb hg hx _ (run_length xs s ρ hb _)

theorem program_spec : Computes ρ (program xs s) (computed xs s ρ) (units b g) := by
  refine (close_spec xs s ρ hb hg hx [] (Nat.zero_le _)).bind ?_
  exact (run_spec xs s ρ hb hg hx _).relax (Nat.mul_le_mul_right _ (rounds_le xs hb hx))

omit hb hg [Nonempty X] in
theorem relation_iff [Nontrivial X] (x y : X) :
    (x,y) ∈ (program xs s).run (service ρ) ↔ Blocks.partition ρ xs s hx x y := by
  rw [(program_spec xs s ρ le_rfl le_rfl hx).run,← List.mem_toFinset,computed_set xs s ρ hx]
  rfl

end GI.FiniteAlgebra.Dispatch.Cost.Partition

module

public import GIReduce.Algebra.Finite.Cost.Bounds.Inputs
public import GIReduce.Algebra.Finite.Cost.Bounds.Stages

@[expose] public section

/-!
# Inspection, dimension and family scans at one node

Charge one materialization of the current dimension at each visit.
A narrow routine scans its family only until finding an active member.
The selection charges include each visited inspection stage.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open RowProgram

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P} {h k : ℕ} {c : Capacity P}

def scan (B : N.Family k) : List (Fin B.size) → ℕ
  | [] => 0
  | i :: is =>
    units (extract (B.block i) N.coords.tests) + if B.active i then 0 else scan B is

def rankLimit (b : ℕ) := (7*b+3)*b

theorem scan_bound (e : Fits c N h) (B : N.Family k) (hb : FamilySize c B)
    (xs : List (Fin B.size)) : scan B xs ≤ xs.length * rankLimit c.b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [scan,List.length_cons,Nat.succ_mul,add_comm]
    refine Nat.add_le_add (by split; exact Nat.zero_le _; exact ih) ?_
    apply (extract_units _ _).trans
    have hr := (hb.lengths i).trans e.width
    have ht := (le_max_right _ _).trans e.width
    unfold rankLimit
    gcongr

def dimCost (N : Frame.{u,v} p P) := units (extract N.coords.gens N.coords.tests)

theorem dim_bound (e : Fits c N h) : dimCost N ≤ rankLimit c.b := by
  apply (extract_units _ _).trans
  have hr := (le_max_left _ _).trans e.width
  have ht := (le_max_right _ _).trans e.width
  unfold rankLimit
  gcongr

def phaseLimit (p : ℕ) (c : Capacity P) :=
  rankLimit c.b + (stageRate P * inspectLimit p c.b c.g + c.b^2 * rankLimit c.b)

def dimensionFee (e : Fits c N h) : Fee (phaseLimit p c) :=
  ⟨dimCost N,(dim_bound e).trans (Nat.le_add_right _ _)⟩

def narrowFee (e : Fits c N h) (B : N.Family k) (hb : FamilySize c B) : Fee (phaseLimit p c) :=
  ⟨dimCost N + (if N.dimension ≤ k then 0 else scan B (List.finRange B.size)),by
    refine Nat.add_le_add (dim_bound e) ?_
    split
    · exact Nat.zero_le _
    · apply (scan_bound e B hb _).trans
      rw [List.length_finRange]
      exact (Nat.mul_le_mul_right _ hb.size).trans (Nat.le_add_left _ _)⟩

def simpleFee (e : Fits c N h) (ha : N.Abelian) : Fee (phaseLimit p c) :=
  ⟨dimCost N + simpleCost N ha,by
    have hp : 0 < stageRate P := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact Nat.add_le_add (dim_bound e) ((simple_bound e ha).trans
      ((Nat.le_mul_of_pos_left _ hp).trans (Nat.le_add_right _ _)))⟩

variable [DecidableEq P]

def mainFee (e : Fits c N h) (hn : 0 < N.dimension) : Fee (phaseLimit p c) :=
  ⟨dimCost N + mainCost hn,Nat.add_le_add (dim_bound e)
    ((main_bound hn e).trans (Nat.le_add_right _ _))⟩

end GI.FiniteAlgebra.Dispatch.Cost

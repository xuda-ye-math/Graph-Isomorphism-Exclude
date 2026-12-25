module

public import GIReduce.Algebra.Finite.Cost.Rows.Cuts

@[expose] public section

/-!
# Unit count for splitting a reduced commutative algebra

In every pass the actual suffix has at most t surviving projections,
where t is the number of separating tests. Thus at most p t candidates
are formed, filtered and deduplicated. The check uses the fixed basis
computed by the program, with no product decomposition supplied.
-/

namespace GI.FiniteAlgebra.RowProgram

open Solvable

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (a : Coordinates (ZMod p) A) {J : Type*}

def refineParts (v : J → A) : List J → Plan (ZMod p) A (List A)
  | [] => (equal a 1 0).bind fun b => .done (if b then [] else [1])
  | i :: is =>
    (refineParts v is).bind fun ys =>
    (candidates p (v i) ys).bind (discard a)

variable [DecidableEq A]

theorem refineParts_run (v : J → A) (xs : List J) :
    (refineParts a v xs).run service = splitList (p := p) v xs := by
  induction xs with
  | nil => simp [refineParts,Query.run,equal_run,splitList]
  | cons i is ih =>
    rw [refineParts,Query.run_bind,ih,Query.run_bind,candidates_run,discard_run,splitList]

def passUnits (p t : ℕ) := t*p*(p+4) + discardUnits (t*p) t

variable [Finite A] [IsReduced A]

theorem refineParts_units (xs : List (Fin (fixedRows a).length)) (hx : xs.Nodup) :
    units (refineParts a (fixedRows a).get xs) ≤
      equalUnits a.tests.length + xs.length * passUnits p a.tests.length := by
  induction xs with
  | nil =>
    rw [refineParts,units_bind,List.length_nil,Nat.zero_mul]
    exact Nat.add_le_add (equal_units _ _ _) le_rfl
  | cons i is ih =>
    have hs := (List.nodup_cons.mp hx).2
    have hl := splitList_bound a is hs
    rw [refineParts,units_bind,refineParts_run,units_bind,candidates_run,
      List.length_cons,Nat.succ_mul,← add_assoc (equalUnits _)]
    refine Nat.add_le_add (ih hs) (Nat.add_le_add ?_ ?_)
    · exact (candidates_units _ _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
    · apply (discard_units _ _).trans
      rw [candidates_length]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hl)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))

def projectors : Plan (ZMod p) A (List A) :=
  (basis a true).bind fun ys => refineParts a ys.get (List.finRange _)

def projectionUnits (p g t : ℕ) := basisUnits p g t + (equalUnits t + t * passUnits p t)

theorem projectors_spec :
    (projectors a).run service = projections a ∧
    units (projectors a) ≤ projectionUnits p a.gens.length a.tests.length := by
  rw [projectors,Query.run_bind,units_bind,basis_fixed,refineParts_run]
  refine ⟨rfl,Nat.add_le_add (basis_units _ _) ?_⟩
  apply (refineParts_units a _ (List.nodup_finRange _)).trans
  rw [List.length_finRange]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (echelon_length _ _)) _

end GI.FiniteAlgebra.RowProgram

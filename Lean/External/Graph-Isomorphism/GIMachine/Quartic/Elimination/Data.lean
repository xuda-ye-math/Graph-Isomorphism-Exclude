module

public import GIReduce.Algebra.Finite.Solve
public import GIMachine.First.Labels.Transform
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Ordered row elimination over the prime field

Rows are visible only through scalar probes. A second list of probes
travels through the same row operations and may record independent
coordinates of the input or any other linear data. The two widths are
public even when there are no rows.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (cs ds : List (V →ₗ[ZMod p] ZMod p)) (xs : List V)

def values (x : V) := cs.map fun c => (c x).val

def row (x : V) := Codec.nat.list.put (values cs x)

def rows := Codec.nat.list.list.put (xs.map (values cs))

def result (x : Option V) := Codec.nat.list.option.put (x.map (values cs))

def tests : List (V → ZMod p) := cs.map fun c : V →ₗ[ZMod p] ZMod p => ⇑c

def pivot (c : V →ₗ[ZMod p] ZMod p) := xs.find? fun x => decide (c x ≠ 0)

def retained := kernelRows xs (tests cs)

def saved := FiniteAlgebra.echelon xs cs

def frame (ys : List V) :=
  First.Labels.pair (rows cs xs) (First.Labels.pair (rows ds xs) (rows ds ys))

def stage (k : ℕ) :=
  frame cs ds (retained (cs.take k) xs) (saved (cs.take k) xs)

/-- The next transition keeps a successful pivot before normalizing it. -/
def next (ys : List V) (c : V →ₗ[ZMod p] ZMod p) :=
  frame cs ds (projectRows c xs) (ys ++ (pivot xs c).toList)

theorem retained_length : (retained cs xs).length = xs.length := kernelRows_length _ _

theorem saved_length : (saved cs xs).length ≤ cs.length := echelon_length _ _

theorem retained_snoc (c : V →ₗ[ZMod p] ZMod p) :
    retained (cs ++ [c]) xs = projectRows c (retained cs xs) := by
  induction cs generalizing xs with
  | nil => rfl
  | cons b cs ih =>
    change retained (cs ++ [c]) (projectRows b xs) = _
    exact ih (projectRows b xs)

theorem saved_snoc (c : V →ₗ[ZMod p] ZMod p) :
    saved (cs ++ [c]) xs = saved cs xs ++ (pivot (retained cs xs) c).toList := by
  induction cs generalizing xs with
  | nil =>
    change FiniteAlgebra.echelon xs [c] = [] ++ (pivot xs c).toList
    rw [FiniteAlgebra.echelon, List.nil_append,pivot]
    cases xs.find? (fun x => decide (c x ≠ 0)) <;> rfl
  | cons b cs ih =>
    change FiniteAlgebra.echelon xs (b :: (cs ++ [c])) =
      FiniteAlgebra.echelon xs (b :: cs) ++ (pivot (retained cs (projectRows b xs)) c).toList
    conv => lhs; rw [FiniteAlgebra.echelon]
    conv => rhs; rw [FiniteAlgebra.echelon]
    cases xs.find? (fun x => decide (b x ≠ 0)) with
    | none => exact ih (projectRows b xs)
    | some y => exact congrArg (List.cons y) (ih (projectRows b xs))

theorem stage_zero : stage cs ds xs 0 = frame cs ds xs [] := by
  rw [stage,List.take_zero]
  rfl

theorem stage_step (j : Fin cs.length) :
    stage cs ds xs (j.val+1) =
      next cs ds (retained (cs.take j.val) xs) (saved (cs.take j.val) xs) (cs.get j) := by
  rw [stage,List.take_succ_eq_append_getElem j.isLt,retained_snoc,saved_snoc]
  rfl

theorem stage_last : stage cs ds xs cs.length = frame cs ds (retained cs xs) (saved cs xs) := by
  rw [stage,List.take_length]

end GI.RAM.Quartic.Elimination

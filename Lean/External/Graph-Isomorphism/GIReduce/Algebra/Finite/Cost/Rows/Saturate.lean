module

public import GIReduce.Algebra.Finite.Cost.Rows.Eliminate
public import GIReduce.Algebra.Finite.Scalar.Operators

@[expose] public section

/-!
# Generating the operator algebra at unit cost

A multiplication by a generator matrix is an operator application
on the space of endomorphisms. Each completed pass shortens the row
list to at most the number of separating probes.
-/

namespace GI.FiniteAlgebra.RowProgram

open Module

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

def images : List (End K V × V) → Plan K V (List V)
  | [] => .done []
  | (T,x) :: ps =>
    .ask (.apply T x) fun y =>
      (images ps).bind fun ys => .done (y.down :: ys)

theorem images_run (ps : List (End K V × V)) :
    (images ps).run service = ps.map fun p => p.1 p.2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨T,x⟩; simp [images,Query.run,service,ih]

theorem images_units (ps : List (End K V × V)) : units (images ps) = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨T,x⟩
    simp [units,images,Query.requests,service] at *
    exact ih

variable (cs : List (V →ₗ[K] K)) (ops : List (End K V)) (xs : List V)

def close : ℕ → Plan K V (List V)
  | 0 => .done xs
  | n+1 =>
    (close n).bind fun ys =>
    (images (ops ×ˢ ys)).bind fun zs =>
    extract (ys ++ zs) cs

theorem close_run (n : ℕ) : (close cs ops xs n).run service = saturate cs ops xs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [close,Query.run_bind,ih,Query.run_bind,images_run,extract_run,saturate,extendRows]

def roundUnits (t o b : ℕ) := o*b + (7*(b+o*b)+3)*t

theorem close_units (n b : ℕ) (ht : cs.length ≤ b) (hx : xs.length ≤ b) :
    units (close cs ops xs n) ≤ n * roundUnits cs.length ops.length b := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact le_rfl
  | succ n ih =>
    have hy : (saturate cs ops xs n).length ≤ b := by
      cases n with
      | zero => exact hx
      | succ m => exact (saturate_length cs ops xs m).trans ht
    rw [close,units_bind,close_run,units_bind,images_units,images_run,List.length_product,Nat.succ_mul]
    refine Nat.add_le_add ih (Nat.add_le_add (Nat.mul_le_mul_left _ hy) ?_)
    apply (extract_units _ _).trans
    rw [List.length_append,List.length_map,List.length_product]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add hy (Nat.mul_le_mul_left _ hy))) _)

variable {G : Type*} [Group G] [FiniteDimensional K V]
    (ρ : LinearRight K G V) (s : List G) (a : Coordinates K V)

def algebra :=
  close (ρ.opTests a) (ρ.opMoves s) [1] (ρ.opTests a).length

theorem algebra_run (hs : listGroup s = ⊤) :
    (algebra ρ s a).run service = (ρ.opCoordinates s a hs).gens :=
  close_run _ _ _ _

def algebraUnits (t g : ℕ) := t * roundUnits t (g+g) (t+1)

omit [FiniteDimensional K V] in
theorem algebra_units :
    units (algebra ρ s a) ≤ algebraUnits (a.gens.length*a.tests.length) s.length := by
  rw [algebraUnits,← ρ.opTests_length a,← ρ.opMoves_length s]
  exact close_units _ _ _ _ _ (Nat.le_succ _) (Nat.succ_pos _)

end GI.FiniteAlgebra.RowProgram

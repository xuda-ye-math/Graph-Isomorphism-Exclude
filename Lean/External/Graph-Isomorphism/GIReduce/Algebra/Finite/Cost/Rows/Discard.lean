module

public import GIReduce.Algebra.Finite.Cost.Rows.Eliminate
public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# Eliminating zero and duplicate vectors with explicit probes

Subtraction followed by a separating list tests equality. Scanning
the already deduplicated suffix retains the final occurrence of each
nonzero vector, exactly as in the field-factor splitting list.
-/

namespace GI.FiniteAlgebra.RowProgram

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

def vanishes (x : V) : List (V →ₗ[K] K) → Plan K V Bool
  | [] => .done true
  | c :: cs =>
    .ask (.probe c x) fun k =>
    .ask (.nonzero k.down) fun b =>
      if b.down then .done false else vanishes x cs

theorem vanishes_run (x : V) (cs : List (V →ₗ[K] K)) :
    (vanishes x cs).run service ↔ ∀ c ∈ cs, c x = 0 := by
  induction cs with
  | nil => simp [vanishes,Query.run]
  | cons c cs ih =>
    by_cases h : c x = 0 <;> simp [vanishes,Query.run,service,h,ih]

theorem vanishes_units (x : V) (cs : List (V →ₗ[K] K)) :
    units (vanishes x cs) ≤ 2*cs.length := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    by_cases h : c x = 0 <;> simp [units,vanishes,Query.requests,service,h] at *
    omega

variable (a : Coordinates K V)

def equal (x y : V) : Plan K V Bool :=
  .ask (.sub x y) fun z => vanishes z.down a.tests

theorem equal_run (x y : V) : (equal a x y).run service ↔ x = y := by
  rw [equal,Query.run,service,vanishes_run]
  exact ⟨fun h => sub_eq_zero.mp (a.separates _ h),
    by rintro rfl c _; simp⟩

def equalUnits (t : ℕ) := 2*t+1

theorem equal_units (x y : V) : units (equal a x y) ≤ equalUnits a.tests.length :=
  Nat.succ_le_succ (vanishes_units (x-y) a.tests)

def seen (x : V) : List V → Plan K V Bool
  | [] => .done false
  | y :: ys =>
    (equal a x y).bind fun b => if b then .done true else seen x ys

theorem seen_run (x : V) (xs : List V) :
    (seen a x xs).run service ↔ x ∈ xs := by
  induction xs with
  | nil => simp [seen,Query.run]
  | cons y ys ih =>
    rw [seen,Query.run_bind]
    by_cases h : x = y <;> simp [equal_run,h,Query.run,ih]

theorem seen_units (x : V) (xs : List V) :
    units (seen a x xs) ≤ xs.length * equalUnits a.tests.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    rw [seen,units_bind,List.length_cons,Nat.succ_mul,add_comm]
    refine Nat.add_le_add ?_ (equal_units a x y)
    split
    · exact Nat.zero_le _
    · exact ih

def discard : List V → Plan K V (List V)
  | [] => .done []
  | x :: xs =>
    (discard xs).bind fun ys =>
    (equal a x 0).bind fun zero =>
      if zero then .done ys else
        (seen a x ys).bind fun b => .done (if b then ys else x::ys)

theorem discard_run [DecidableEq V] (xs : List V) :
    (discard a xs).run service = (xs.filter fun x => decide (x ≠ 0)).dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [discard,Query.run_bind,Query.run_bind,ih]
    by_cases h : x = 0
    · simp [h,equal_run,Query.run]
    · simp only [equal_run,h,ite_false,Query.run_bind,Query.run,seen_run,
        List.filter_cons,decide_eq_true_eq,ne_eq,not_false_eq_true,ite_true,List.dedup_cons']

theorem discard_length (xs : List V) : ((discard a xs).run service).length ≤ xs.length := by
  classical
  rw [discard_run]
  exact (List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)

def discardUnits (n t : ℕ) := n*(n*equalUnits t)

theorem discard_units (xs : List V) : units (discard a xs) ≤ discardUnits xs.length a.tests.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [discard,units_bind,units_bind,List.length_cons,discardUnits,Nat.succ_mul,Nat.succ_mul]
    refine Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) ?_
    rw [add_comm]
    refine Nat.add_le_add ?_ (equal_units a x 0)
    split
    · exact Nat.zero_le _
    · rw [units_bind]
      exact (seen_units a x _).trans (Nat.mul_le_mul_right _ (discard_length a xs))

end GI.FiniteAlgebra.RowProgram

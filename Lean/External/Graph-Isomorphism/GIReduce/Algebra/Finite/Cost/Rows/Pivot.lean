module

public import GIReduce.Algebra.Finite.Kernel
public import GIReduce.Query

@[expose] public section

/-!
# Vector-operation dialogues for elimination

The operations are evaluation of a supplied probe or operator, a field
zero test or inversion, and vector scaling or subtraction. List control
and representation costs are separate. The probe interface also covers
functions that are linear only on the rows currently under consideration.
-/

namespace GI.FiniteAlgebra.RowProgram

universe u v

inductive Op (K : Type u) (V : Type v)
  | probe (f : V → K) (x : V)
  | apply (T : V → V) (x : V)
  | nonzero (a : K)
  | inv (a : K)
  | scale (a : K) (x : V)
  | sub (x y : V)

variable {K : Type u} {V : Type v}

def Reply : Op K V → Type (max u v)
  | .probe .. | .inv .. => ULift.{v} K
  | .apply .. | .scale .. | .sub .. => ULift.{u} V
  | .nonzero .. => ULift.{max u v} Bool

abbrev Plan (K : Type u) (V : Type v) := Query (Reply (K := K) (V := V))

variable [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

def service : ∀ q : Op K V, Reply q
  | .probe f x => ⟨f x⟩
  | .apply T x => ⟨T x⟩
  | .nonzero a => ⟨decide (a ≠ 0)⟩
  | .inv a => ⟨a⁻¹⟩
  | .scale a x => ⟨a • x⟩
  | .sub x y => ⟨x - y⟩

def units {α : Type*} (z : Plan K V α) := (z.requests service).length

theorem units_bind {α β : Type*} (z : Plan K V α) (g : α → Plan K V β) :
    units (z.bind g) = units z + units (g (z.run service)) := by
  simp [units]

def pivot (f : V → K) : List V → Plan K V (Option V)
  | [] => .done none
  | x :: xs =>
    .ask (.probe f x) fun a =>
    .ask (.nonzero a.down) fun b =>
      if b.down then .done (some x) else pivot f xs

def projectAlong (f : V → K) (v : V) : List V → Plan K V (List V)
  | [] => .done []
  | x :: xs =>
    .ask (.probe f x) fun a =>
    .ask (.scale a.down v) fun y =>
    .ask (.sub x y.down) fun z =>
      (projectAlong f v xs).bind fun ys => .done (z.down :: ys)

def project (f : V → K) (xs : List V) : Plan K V (List V) :=
  (pivot f xs).bind fun
    | none => .done xs
    | some y =>
      .ask (.probe f y) fun a =>
      .ask (.inv a.down) fun b =>
      .ask (.scale b.down y) fun v =>
        projectAlong f v.down xs

variable (f : V → K) (v : V) (xs : List V)

theorem pivot_run :
    (pivot f xs).run service = xs.find? (fun x => decide (f x ≠ 0)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x = 0 <;> simp [pivot,Query.run,service,h,ih]

theorem pivot_units : units (pivot f xs) ≤ 2*xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : f x = 0 <;> simp [units,pivot,Query.requests,service,h] at *
    omega

theorem along_run :
    (projectAlong f v xs).run service = xs.map fun x => x - f x • v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [projectAlong,Query.run,service,ih]

theorem along_units : units (projectAlong f v xs) = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [units,projectAlong,Query.requests,service] at *
    omega

theorem project_run : (project f xs).run service = projectRows f xs := by
  rw [project,Query.run_bind,pivot_run,projectRows]
  cases xs.find? (fun x => decide (f x ≠ 0))
  · rfl
  · simp [Query.run,service,along_run]

theorem project_units : units (project f xs) ≤ 5*xs.length + 3 := by
  rw [project,units_bind,pivot_run]
  have h := pivot_units f xs
  split
  · change units (pivot f xs) + 0 ≤ _
    omega
  · rename_i y _
    have ht := along_units f ((f y)⁻¹ • y) xs
    simp only [units,Query.requests,service,List.length_cons] at h ht ⊢
    omega

end GI.FiniteAlgebra.RowProgram

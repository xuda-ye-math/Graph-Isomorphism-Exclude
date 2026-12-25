module

public import GIReduce.Algebra.Finite.Cost.Rows.Frobenius
public import GIReduce.Algebra.Finite.Cost.Rows.Discard
public import GIReduce.Algebra.Finite.Selection.Labels

@[expose] public section

/-!
# Enumerating the prime-field slices of projection pieces

Each pair of a current piece and a prime-field value gives one
candidate. Multiplying by the scalar uses vector scaling at one.
The exponent p-1 is evaluated by individual ring multiplications.
-/

namespace GI.FiniteAlgebra.RowProgram

open Solvable

variable {K V α β : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]

def collect (f : α → Plan K V β) : List α → Plan K V (List β)
  | [] => .done []
  | x :: xs =>
    (f x).bind fun y =>
    (collect f xs).bind fun ys => .done (y::ys)

theorem collect_run (f : α → Plan K V β) (xs : List α) :
    (collect f xs).run service = xs.map (fun x => (f x).run service) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect,Query.run,ih]

theorem collect_units (f : α → Plan K V β) (xs : List α) (b : ℕ)
    (h : ∀ x, units (f x) ≤ b) :
    units (collect f xs) ≤ xs.length*b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [collect,units_bind,units_bind,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h x)

variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]

def slice (x y : A) (c : ZMod p) : Plan (ZMod p) A A :=
  .ask (.scale c 1) fun r =>
  .ask (.sub x r.down) fun t =>
  (power p t.down (p-1)).bind fun v =>
  .ask (.sub 1 v) fun z =>
  .ask (.apply (fun a => a*y) z.down) fun u => .done u.down

theorem slice_run (x y : A) (c : ZMod p) :
    (slice p x y c).run service = cut p x c * y := by
  rw [slice,Query.run,service,Query.run,service,Query.run_bind,power_run,
    cut,Algebra.algebraMap_eq_smul_one]
  rfl

theorem slice_units (x y : A) (c : ZMod p) :
    units (slice p x y c) ≤ p+4 := by
  change units ((power p (x-c • (1 : A)) (p-1)).bind fun v =>
    .ask (.sub 1 v) fun z =>
    .ask (.apply (fun a => a*y) z.down) fun u => .done u.down) + 2 ≤ _
  rw [units_bind,power_units]
  change p-1+2+2 ≤ _
  omega

def candidates (x : A) (ys : List A) : Plan (ZMod p) A (List A) :=
  collect (fun z : A × ℕ => slice p x z.1 z.2) (ys ×ˢ List.range p)

theorem candidates_run (x : A) (ys : List A) :
    (candidates p x ys).run service = ys.flatMap (cuts p x) := by
  rw [candidates,collect_run]
  simp only [slice_run]
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.product_cons,List.map_append,ih,List.map_map,List.flatMap_cons]
    rfl

theorem candidates_units (x : A) (ys : List A) :
    units (candidates p x ys) ≤ ys.length*p*(p+4) := by
  apply (collect_units _ _ _ (fun _ => slice_units _ _ _ _)).trans
  rw [List.length_product,List.length_range]

theorem candidates_length (x : A) (ys : List A) :
    (ys.flatMap (cuts p x)).length = ys.length*p := by
  rw [← candidates_run,candidates,collect_run,List.length_map,List.length_product,List.length_range]

end GI.FiniteAlgebra.RowProgram

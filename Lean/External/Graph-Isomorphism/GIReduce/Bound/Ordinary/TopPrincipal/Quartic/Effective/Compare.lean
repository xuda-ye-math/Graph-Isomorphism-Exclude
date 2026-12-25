module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Projection

@[expose] public section

/-!
# A single field program for equality of two projected readings

The two lists have a common index order. Compare only the field
values and stop at the first unequal pair. A failed pivot scan returns
none, which is impossible for the specified matrix unit input.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

variable {F X R T : Type} {I K : X → Type} [One F] [Neg F] (f : ∀ q : Op F, Reply q)

def same : Entries T F → Entries T F → Plan F Bool
  | [], [] => .done true
  | (_,x) :: xs, (_,y) :: ys =>
    .ask (.mul (-1) y) fun a =>
      .ask (.add x a) fun b => .ask (.nonzero b) fun c => match c with
        | true => .done false
        | false => same xs ys
  | _, _ => .done false

theorem same_count (xs ys : Entries T F) :
    ((same xs ys).requests f).length ≤ 3 * xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact Nat.zero_le _
  | cons x xs ih =>
    rcases x with ⟨i,u⟩
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      rcases y with ⟨j,v⟩
      simp only [same,Query.requests,List.length_cons,Nat.mul_succ]
      split
      · simp only [Query.requests,List.length_nil]
        omega
      · exact Nat.add_le_add_right (ih ys) 3

namespace Input

variable (D : Input F X R I) [Zero F] [DecidableEq R]
    (rows : List T) (p : T → Four (∀ i, I i) → X → F) (v w : R → F)

def compare : Plan F (Option Bool) := D.locate.bind fun
  | none => .done none
  | some z => (D.project z rows p v).bind fun x => (D.project z rows p w).bind fun y =>
    (same x y).bind fun b => .done (some b)

def projectCost (n : ℕ) :=
  D.columns.length * (D.cost + 1) + (D.columns.length ^ 2 + D.columns.length ^ 4) +
    n * (D.columns.length ^ 4 * (D.slots.length + 2))

def compareCost (n : ℕ) :=
  D.rows.length ^ 2 * (D.cost + 1) + (D.projectCost n + (D.projectCost n + 3 * n))

theorem compare_count :
    ((D.compare rows p v w).requests f).length ≤ D.compareCost rows.length := by
  rw [compare,Query.requests_bind,List.length_append,compareCost]
  apply Nat.add_le_add (D.locate_count f)
  cases D.locate.run f with
  | none => exact Nat.zero_le _
  | some z =>
    simp only [Query.requests_bind,List.length_append,Query.requests,List.length_nil,Nat.add_zero]
    apply Nat.add_le_add (D.project_count f z rows p v)
    apply Nat.add_le_add (D.project_count f z rows p w)
    refine (same_count f _ _).trans ?_
    rw [project,Query.run_bind,Query.visit_run,List.length_map]

end Input
end GI.Vector.Coordinates.Decompose.Effective

namespace GI.Vector.Coordinates.Decompose.Effective

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F X R T : Type} [Field F] [DecidableEq F]

theorem same_load (xs : List T) (v w : T → F) :
    (same (load xs v) (load xs w)).run arithmetic = true ↔ load xs v = load xs w := by
  induction xs with
  | nil => simp only [load,List.map_nil,same,Query.run]
  | cons i xs ih =>
    change (same ((i,v i) :: load xs v) ((i,w i) :: load xs w)).run arithmetic = true ↔
      (i,v i) :: load xs v = (i,w i) :: load xs w
    rw [same,Query.run,Query.run,Query.run]
    by_cases h : v i = w i <;> simp [arithmetic,← sub_eq_add_neg,sub_eq_zero,h,ih,Query.run]

namespace Input

variable {I K : X → Type} [DecidableEq R] {G U : Type} [Group G] [AddCommGroup U] [Module F U]
    {V W : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X} (D : Input F X R I)
    (S : System ρ π V) (a : Basis R F U) (b : ∀ i, Basis (I i) F (V i))
    [Fintype X] [Fintype R] [DecidableEq X] [∀ i, DecidableEq (I i)] [Fintype (∀ i, I i)]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]
    (h : D.Valid S a b) (c : ∀ i, Basis (K i) F (W i))
    (q : ∀ i, FourthPower.Space F (V i) →ₗ[F] W i)
    (p : ∀ i, K i → Four (I i) → F) (hp : MatrixRows b c q p)
    (rows : List (∀ i, K i)) (hr : Listing rows)

include h hp hr in
theorem compare_run (x y : U) :
    let ans := (D.compare rows (assemble p) (a.repr x) (a.repr y)).run arithmetic
    ans ≠ none ∧ (ans = some true ↔
      quotientMap q (fourth F (Units.tensorIso S) (FourthPower.tensor F x)) =
      quotientMap q (fourth F (Units.tensorIso S) (FourthPower.tensor F y))) := by
  obtain ⟨z,hz,hs⟩ := D.locate_spec S a b h
  simp only [compare,Query.run_bind,hz,Query.run,ne_eq,reduceCtorEq,not_false_eq_true,true_and,
    Option.some.injEq]
  rw [← project_eq b c q p D S a h z hs hp rows hr,
    project_run b c q p D S a h z hs hp,project_run b c q p D S a h z hs hp,same_load]

end Input
end GI.Vector.Coordinates.Decompose.Effective

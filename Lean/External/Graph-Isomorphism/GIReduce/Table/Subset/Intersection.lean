module

public import GIReduce.Position.Batches.Coupling
public import GIReduce.Query.Visit
public import GITheory.Table.Subset.Domain

@[expose] public section

/-!
# The coset intersection interface for subset matching

The dialogue knows what to do with an empty entry. Only intersections
of two nonempty generator cosets are sent to the service.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G]

abbrev Result (G : Type*) := Option (GeneratorCoset G)
abbrev Plan (G : Type*) [Group G] := Query (Pair.Reply (H := G))
abbrev Cells (G X : Type*) := X → X → Result G

def meaning (c : Cells G X) : Table G X := fun i j => answers (c i j)

def meet (a b : Result G) : Plan G (Result G) :=
  match a,b with
  | some u, some v => .ask ⟨u,v⟩ fun r => .done r.answer
  | _,_ => .done none

def whole (s : List G) : Result G := some ⟨s,1⟩

theorem whole_correct {s : List G} (h : listGroup s = ⊤) : answers (whole s) = Set.univ := by
  change RightSet (listGroup s) 1 = _
  rw [h]
  exact Set.eq_univ_of_forall fun _ => Subgroup.mem_top _

variable (f : ∀ q : Pair G, q.Reply)

theorem meet_exact (a b : Result G) : answers ((meet a b).run f) = answers a ∩ answers b := by
  cases a with
  | none => exact (Set.empty_inter _).symm
  | some u =>
    cases b with
    | none => exact (Set.inter_empty _).symm
    | some v => exact (f ⟨u,v⟩).sound

theorem meet_count (a b : Result G) : ((meet a b).requests f).length ≤ 1 := by
  cases a <;> cases b <;> simp [meet,Query.requests]

theorem meet_short (a b : Result G) :
    GI.Position.BudgetTest.Short ((meet a b).run f) := by
  cases a with
  | none => exact fun _ h => by contradiction
  | some u =>
    cases b with
    | none => exact fun _ h => by contradiction
    | some v => exact (f ⟨u,v⟩).short

end GI.Tables.Subset

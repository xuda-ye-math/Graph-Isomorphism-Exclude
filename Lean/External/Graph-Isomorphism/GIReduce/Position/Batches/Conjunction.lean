module

public import GIReduce.Table.Subset.Intersection

@[expose] public section

/-!
# Intersecting a nonempty list of saved cosets

The first coset supplies the initial answer. Every later intersection
uses at most one question and keeps the generator list short.
-/

namespace GI.Position.Batches.Coupling

open GI.FiniteAlgebra.Transport BudgetTest Tables.Subset

variable {T : Type*} [Group T] (f : ∀ p : Pair T, p.Reply)

def combine (a : Result T) : List (Result T) → Plan T (Result T)
  | [] => .done a
  | b :: bs => (meet a b).bind fun c => combine c bs

theorem combine_iff (v : T) (a : Result T) (bs : List (Result T)) :
    v ∈ answers ((combine a bs).run f) ↔
      v ∈ answers a ∧ ∀ b ∈ bs, v ∈ answers b := by
  induction bs generalizing a with
  | nil => simp [combine,Query.run]
  | cons b bs ih =>
    rw [combine,Query.run_bind,ih,meet_exact,Set.mem_inter_iff,List.forall_mem_cons,and_assoc]

theorem combine_count (a : Result T) (bs : List (Result T)) :
    ((combine a bs).requests f).length ≤ bs.length := by
  induction bs generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [combine,Query.requests_bind,List.length_append,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add (ih _) (meet_count f _ _)

theorem combine_short (a : Result T) (bs : List (Result T)) (ha : Short a) :
    Short ((combine a bs).run f) := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    rw [combine,Query.run_bind]
    exact ih _ (meet_short f _ _)

def intersect : List (Result T) → Plan T (Result T)
  | [] => .done none
  | a :: bs => combine a bs

theorem intersect_iff (v : T) (bs : List (Result T)) (hb : bs ≠ []) :
    v ∈ answers ((intersect bs).run f) ↔ ∀ b ∈ bs, v ∈ answers b := by
  cases bs with
  | nil => contradiction
  | cons a bs => rw [intersect,combine_iff,List.forall_mem_cons]

theorem intersect_count (bs : List (Result T)) :
    ((intersect bs).requests f).length ≤ bs.length - 1 := by
  cases bs with
  | nil => exact le_rfl
  | cons a bs => exact combine_count f a bs

theorem intersect_short (bs : List (Result T)) (h : ∀ b ∈ bs, Short b) :
    Short ((intersect bs).run f) := by
  cases bs with
  | nil => exact fun _ h => by contradiction
  | cons a bs => exact combine_short f a bs (h _ List.mem_cons_self)

end GI.Position.Batches.Coupling

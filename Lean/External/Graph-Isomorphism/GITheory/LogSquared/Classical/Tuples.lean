module

public import GITheory.LogSquared.Classical.SearchSpace

@[expose] public section

/-!
# Enumerating every ordered tuple at a single search length
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

def tuples {A : Type*} (u : List A) : (n : ℕ) → List (Fin n → A)
  | 0 => [Fin.elim0]
  | n+1 => u.flatMap fun x => (tuples u n).map fun y => Fin.cons x y

theorem tuples_all {A : Type*} {u : List A} (hu : ∀ x, x ∈ u) (n : ℕ) :
    ∀ v : Fin n → A, v ∈ tuples u n := by
  induction n with
  | zero =>
    intro v
    exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    intro v
    rw [tuples]
    refine List.mem_flatMap.mpr ⟨v 0,hu _,List.mem_map.mpr ⟨fun j => v j.succ,ih _,?_⟩⟩
    funext j
    cases j using Fin.cases <;> simp

theorem tuples_size {A : Type*} (u : List A) (n : ℕ) :
    (tuples u n).length = u.length^n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    rw [tuples,pow_succ',← ih]
    clear ih
    generalize tuples u n = t
    induction u with
    | nil => simp
    | cons x u h =>
      rw [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,
        Nat.add_mul,one_mul,add_comm]

theorem tuples_bound {A : Type*} [Fintype A] {u : List A} (hl : u.length ≤ Fintype.card A)
    {h : ℕ} (hh : 0 < h) :
    (tuples u (searchLength (Fintype.card A) h)).length ≤ h^768 := by
  rw [tuples_size]
  exact (Nat.pow_le_pow_left hl _).trans (search_volume _ hh)

end GI.LogSquared.Classical.Twist.Data

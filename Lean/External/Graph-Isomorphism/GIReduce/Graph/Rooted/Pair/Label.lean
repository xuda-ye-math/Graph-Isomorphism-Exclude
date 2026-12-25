module

public import GIReduce.Graph.Rooted.Picture

@[expose] public section

/-!
# Original labels for a pair of rooted components

The first interval contains the original left labels. The second
starts at the full order of the input graph. Unrelated components
leave gaps. The two selected roots are the only initial marks.
-/

namespace GI.Graph.Rooted.Pair

open SimpleGraph

variable {n : ℕ} (G H : SimpleGraph (Fin n)) (a b : Fin n)

abbrev At (G : SimpleGraph (Fin n)) (a : Fin n) := G.connectedComponentMk a

abbrev V := (At G a) ⊕ (At H b)

abbrev U : SimpleGraph (V G H a b) := (At G a).toSimpleGraph ⊕g (At H b).toSimpleGraph

abbrev R : Set (V G H a b) := roots (⟨a,rfl⟩ : At G a) (⟨b,rfl⟩ : At H b)

def label : V G H a b → ℕ
  | .inl x => x.val.val
  | .inr y => n + y.val.val

@[simp] theorem label_left (x : At G a) : label G H a b (.inl x) = x.val.val := rfl

@[simp] theorem label_right (y : At H b) : label G H a b (.inr y) = n + y.val.val := rfl

theorem label_injective : Function.Injective (label G H a b) := by
  rintro (x | x) (y | y) h
  · exact congrArg Sum.inl (Subtype.ext (Fin.ext h))
  · rw [label_left, label_right] at h
    omega
  · rw [label_right, label_left] at h
    omega
  · exact congrArg Sum.inr (Subtype.ext (Fin.ext (Nat.add_left_cancel h)))

theorem label_lt (v : V G H a b) : label G H a b v < n+n := by
  cases v with
  | inl x => exact x.val.isLt.trans_le (Nat.le_add_right _ _)
  | inr y => exact Nat.add_lt_add_left y.val.isLt n

def base (n a b i : ℕ) : ℕ := if i = a then 1 else if i = n+b then 1 else 0

theorem base_iff (i : ℕ) :
    base n a.val b.val i = 1 ↔
      ∃ v ∈ explored (U G H a b) (R G H a b) 0, label G H a b v = i := by
  rw [explored_zero]
  simp only [R, roots, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · unfold base
    split
    · rename_i hi
      exact fun _ => ⟨_, .inl rfl, hi.symm⟩
    split
    · rename_i hi
      exact fun _ => ⟨_, .inr rfl, hi.symm⟩
    exact fun h => (Nat.zero_ne_one h).elim
  · rintro ⟨v, rfl | rfl, rfl⟩
    · simp [base]
    · simp [base]

end GI.Graph.Rooted.Pair

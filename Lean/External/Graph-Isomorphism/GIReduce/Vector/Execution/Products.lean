module

public import GIReduce.Algebra.Finite.RowBasis

@[expose] public section

/-!
# Closing a list of algebra generators under products

Each round keeps a basis and appends all its pairwise products.
The span is monotone. A stationary span is multiplicatively closed.
After one more round than the dimension the list generates the
smallest multiplicatively closed subspace containing the input.
-/

noncomputable section

namespace GI.FiniteAlgebra.Products

open Module

variable {F R : Type*} [Field F] [Ring R] [Algebra F R] {n : ℕ}
  (b : Basis (Fin n) F R) (rs : List R)

def extend (xs : List R) := xs ++ (xs ×ˢ xs).map fun z => z.1 * z.2

theorem length (xs : List R) : (extend xs).length = xs.length + xs.length * xs.length := by
  rw [extend,List.length_append,List.length_map,List.length_product]

theorem grow (xs : List R) : rowSpan F xs ≤ rowSpan F (extend xs) :=
  Submodule.span_le.mpr fun _ h => row_mem (List.mem_append_left _ h)

theorem products (xs : List R) :
    rowSpan F xs * rowSpan F xs ≤ rowSpan F (extend xs) := by
  unfold rowSpan
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact row_mem (List.mem_append_right _
    (List.mem_map.mpr ⟨(x,y),List.mem_product.mpr ⟨hx,hy⟩,rfl⟩))

theorem bounded (xs : List R) {A : Submodule F R} (hA : A * A ≤ A)
    (h : rowSpan F xs ≤ A) : rowSpan F (extend xs) ≤ A := by
  apply Submodule.span_le.mpr
  intro z hz
  rcases List.mem_append.mp hz with h₁ | h₁
  · exact h (row_mem h₁)
  obtain ⟨⟨x,y⟩,h₂,rfl⟩ := List.mem_map.mp h₁
  obtain ⟨hx,hy⟩ := List.mem_product.mp h₂
  exact hA (Submodule.mul_mem_mul (h (row_mem hx)) (h (row_mem hy)))

variable [DecidableEq F]

def rounds : ℕ → List R
  | 0 => basisRows b rs
  | k+1 => basisRows b (extend (rounds k))

theorem rounds_length (k : ℕ) : (rounds b rs k).length ≤ n := by
  cases k <;> exact (basisRows_correct b _).1

theorem workspace (k : ℕ) : (extend (rounds b rs k)).length ≤ n + n*n := by
  rw [length]
  have h := rounds_length b rs k
  exact Nat.add_le_add h (Nat.mul_le_mul h h)

variable (A : Submodule F R) (ha : rowSpan F rs ≤ A) (hm : A * A ≤ A)
    (least : ∀ U : Submodule F R, rowSpan F rs ≤ U → U * U ≤ U → A ≤ U)

include ha hm least in
theorem invariant (k : ℕ) :
    let U := rowSpan F (rounds b rs k)
    rowSpan F rs ≤ U ∧ U ≤ A ∧ (A ≤ U ∨ k ≤ finrank F U) := by
  let : Module.Finite F R := Module.Finite.of_basis b
  induction k with
  | zero =>
    have h : rowSpan F (rounds b rs 0) = rowSpan F rs := (basisRows_correct b rs).2.1
    exact ⟨h.ge,h.le.trans ha,Or.inr (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    let xs := rounds b rs k
    have hs : rowSpan F (rounds b rs (k+1)) = rowSpan F (extend xs) :=
      (basisRows_correct b _).2.1
    dsimp only
    rw [hs]
    have h := grow (F := F) xs
    refine ⟨h₁.trans h,bounded xs hm h₂,?_⟩
    rcases h₃ with hd | hd
    · exact Or.inl (hd.trans h)
    by_cases he : rowSpan F (extend xs) ≤ rowSpan F xs
    · exact Or.inl ((least _ h₁ ((products xs).trans he)).trans h)
    exact Or.inr (lt_of_le_of_lt hd (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge h he)))

def close := rounds b rs (n+1)

include ha hm least in
theorem correct : rowSpan F (close b rs) = A := by
  let : Module.Finite F R := Module.Finite.of_basis b
  obtain ⟨_,hu,h⟩ := invariant b rs A ha hm least (n+1)
  have hle := (rowSpan F (rounds b rs (n+1))).finrank_le
  rw [finrank_eq_card_basis b,Fintype.card_fin] at hle
  exact le_antisymm hu (h.resolve_right (fun h' => Nat.not_succ_le_self _ (h'.trans hle)))

end GI.FiniteAlgebra.Products

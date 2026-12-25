module

public import GITheory.Group.Primitive.Order

@[expose] public section

/-!
# Integer counts for uniform images

A bijection between any two fibers suffices for the counting identity.
This will be used both for a single point under a stabilizer and for an
ordered pair under a doubly transitive group.
-/

namespace GI.Splitting

open Equiv Primitive
open scoped Classical

noncomputable section

variable {U X : Type*} [Fintype U] [DecidableEq X] (f : U → X) {D : Finset X}

def Uniform (D : Finset X) : Prop :=
  (∀ g, f g ∈ D) ∧ ∀ a ∈ D, ∀ b ∈ D, ∃ e : U ≃ U, ∀ g, f g = a ↔ f (e g) = b

omit [DecidableEq X] in
theorem fiber {x y : X} (h : Uniform f D) (hx : x ∈ D) (hy : y ∈ D) :
    count (fun g => f g = x) = count (fun g => f g = y) := by
  obtain ⟨e,he⟩ := h.2 x hx y hy
  exact count_equiv e he

theorem uniform_hits (h : Uniform f D) {x : X} (hx : x ∈ D)
    {A : Finset X} (ha : A ⊆ D) :
    (∑ g : U, if f g ∈ A then (1 : ℕ) else 0) =
      A.card * count (fun g => f g = x) := by
  let S := Finset.univ.filter fun g => f g ∈ A
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := A)
    (fun _ hg => (Finset.mem_filter.mp hg).2)]
  calc
    _ = ∑ _ ∈ A, count (fun g => f g = x) := by
      apply Finset.sum_congr rfl
      intro a hA
      rw [← fiber f h (ha hA) hx]
      unfold count
      congr 1
      ext g
      simp [S]
      exact fun he => he.symm ▸ hA
    _ = _ := by simp

theorem proportional (h : Uniform f D) {A : Finset X} (ha : A ⊆ D) :
    D.card * (∑ g : U, if f g ∈ A then (1 : ℕ) else 0) = A.card * Fintype.card U := by
  cases isEmpty_or_nonempty U with
  | inl h' => simp
  | inr h' =>
    obtain ⟨g⟩ := h'
    have he := uniform_hits f h (h.1 g) (Finset.Subset.refl D)
    simp only [h.1, ite_true, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at he
    rw [uniform_hits f h (h.1 g) ha, he, mul_left_comm]

end
end GI.Splitting

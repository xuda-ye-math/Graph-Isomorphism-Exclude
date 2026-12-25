module

public import GIE.Closure.Count

@[expose] public section

/-! # A fixed round count for finite descending relations -/

noncomputable section
namespace GIE.Closure

open Equiv

variable {V W C D : Type}

def rounds {A : Type} (f : A → A) (a : A) : ℕ → A
  | 0 => a
  | i+1 => f (rounds f a i)

theorem unchanged {A : Type} {f : A → A} {a : A} {i : ℕ} (h : f (rounds f a i) = rounds f a i)
    {j : ℕ} (hj : i ≤ j) : rounds f a j = rounds f a i := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [rounds,ih,h]

theorem descent {A : Type} (f : A → A) (size : A → ℕ)
    (drop : ∀ a, f a ≠ a → size (f a) < size a) (a : A) (i : ℕ) :
    f (rounds f a i) = rounds f a i ∨ size (rounds f a i) + i ≤ size a := by
  by_cases eq : f (rounds f a i) = rounds f a i
  · exact .inl eq
  right
  have h : ∀ j ≤ i, size (rounds f a j) + j ≤ size a := by
    intro j
    induction j with
    | zero => simp [rounds]
    | succ j ih =>
      intro h
      have ne : f (rounds f a j) ≠ rounds f a j := by
        intro he
        exact eq (by rw [unchanged he (by omega : j ≤ i),he])
      have := drop _ ne
      have := ih (by omega)
      rw [rounds]
      omega
  exact h i le_rfl

abbrev Relation (V : Type) := V → V → Prop

def weight (P : Relation V) := amount (fun z : V × V => P z.1 z.2)

theorem fixed [Finite V] {f : Relation V → Relation V} (h : ∀ P, f P ≤ P)
    (P : Relation V) {n : ℕ} (hn : Nat.card (V × V) ≤ n) :
    f (rounds f P n) = rounds f P n := by
  have d : ∀ Q, f Q ≠ Q → weight (f Q) < weight Q := by
    intro Q ne
    obtain ⟨x,y,hx,hy⟩ : ∃ x y, Q x y ∧ ¬f Q x y := by
      by_contra! hl
      exact ne (le_antisymm (h Q) hl)
    exact strict (fun z => h Q z.1 z.2) (w := (x,y)) hx hy
  by_contra he
  have m := (descent f weight d P n).resolve_left he
  have u := d _ he
  have k : weight P ≤ Nat.card (V × V) := Finite.card_subtype_le _
  omega

end GIE.Closure

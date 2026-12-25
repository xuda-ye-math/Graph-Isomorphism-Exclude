module

public import GIE.Flow.Tight
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! # Biregular edges transfer a fraction without loss -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} {R : V → V → Prop}
variable {A B C S T U W X Y Z P Q : Finset V} {u v x y : V} {k t : ℕ}

def count (R : V → V → Prop) (B : Finset V) (x : V) := (B.filter (R x)).card

def mass (R : V → V → Prop) (A B : Finset V) := ∑ x ∈ A, count R B x

theorem reverse_mass (R : V → V → Prop) (A B : Finset V) :
    mass R A B = mass (flip R) B A := by
  simp only [mass,count,card_filter,flip]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases e : R x y <;> simp only [e,ite_true,ite_false]

def Regular (R : V → V → Prop) (A B : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → count R B x = count R B y

theorem Regular.mass_on (h : Regular R A B) (hx : x ∈ A) (hu : U ⊆ A) :
    mass R U B = U.card * count R B x := by
  unfold mass
  rw [sum_congr (s₂ := U) (g := fun _ => count R B x) rfl
    (fun _ hv => h (hu hv) hx),sum_const]
  rfl

def Spread (R : V → V → Prop) (A B : Finset V) : Prop :=
  ∀ U ⊆ A, ∀ T ⊆ B, (∀ x ∈ U, ∀ y ∈ B, R x y → y ∈ T) →
    U.card * B.card ≤ T.card * A.card

theorem mass_into (hu : U ⊆ A) (h : ∀ x ∈ U, ∀ y ∈ B, R x y → y ∈ T) :
    mass R U B ≤ mass R A T := by
  calc
    _ ≤ mass R U T := by
      apply sum_le_sum
      intro x hx
      apply card_le_card
      intro y hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h _ hx _ a b,b⟩
    _ ≤ _ := sum_le_sum_of_subset hu

theorem spread (p : Regular R A B) (q : Regular (flip R) B A)
    (a : x ∈ A) (b : y ∈ B) (e : R x y) : Spread R A B := by
  intro U hu T ht h
  have f := mass_into hu h
  rw [p.mass_on a hu,reverse_mass,q.mass_on b ht] at f
  have g := reverse_mass R A B
  rw [p.mass_on a Subset.rfl,q.mass_on b Subset.rfl] at g
  have r : 0 < count R B x := card_pos.mpr ⟨y,mem_filter.mpr ⟨b,e⟩⟩
  apply Nat.le_of_mul_le_mul_right _ r
  rw [Nat.mul_assoc T.card, g, ← Nat.mul_assoc, Nat.mul_right_comm U.card,
    Nat.mul_right_comm T.card]
  exact Nat.mul_le_mul_right _ f

theorem Spread.mono {D : V → V → Prop} (h : Spread R A B)
    (f : ∀ x ∈ A, ∀ y ∈ B, R x y → D x y) : Spread D A B := by
  intro S u T v w
  exact h S u T v (fun x hx y hy e => w x hx y hy (f x (u hx) y hy e))

end GIE.Flow

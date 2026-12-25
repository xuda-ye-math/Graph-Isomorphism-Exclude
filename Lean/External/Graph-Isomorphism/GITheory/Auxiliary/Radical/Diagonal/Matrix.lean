module

public import GITheory.Auxiliary.Radical.Diagonal.Average

@[expose] public section

/-!
# A signed diagonal for each simple matrix block

The balance identity is stated against an arbitrary biadditive test.
This form suffices for derivations without introducing tensor products.
-/

noncomputable section

namespace GI.Auxiliary.Radical.Diagonal

open Matrix
open scoped Classical

variable {K Z ι : Type*} [Field K] [Fintype K] [AddCommGroup Z] [Fintype ι] [DecidableEq ι]

universe u

structure Witness (C : Type u) (Z : Type*) [Ring C] [AddCommGroup Z] where
  I : Type u
  finite : Fintype I
  x : I → C
  y : I → C
  mass : ∑ i, x i * y i = -1
  balance : ∀ (a : C) (f : C →+ C →+ Z), ∑ i, f (a*x i) (y i) = ∑ i, f (x i) (y i*a)

attribute [instance] Witness.finite

omit [Fintype K] in
theorem expand (f : Block ι K →+ Block ι K →+ Z) (a : Block ι K) (j r : ι) (u : Kˣ) :
    f (a * single j r (u : K)) (single r j (↑u⁻¹ : K)) =
      ∑ i, f (single i r (a i j*u)) (single r j (↑u⁻¹ : K)) := by
  rw [column]
  exact map_sum (f.flip (single r j (↑u⁻¹ : K))) _ _

theorem balance (f : Block ι K →+ Block ι K →+ Z) (a : Block ι K) (r : ι) :
    ∑ j, ∑ u : Kˣ, f (a * single j r (u : K)) (single r j (↑u⁻¹ : K)) =
      ∑ i, ∑ u : Kˣ, f (single i r (u : K)) (single r i (↑u⁻¹ : K) * a) := by
  simp only [expand,row,map_sum]
  rw [show (∑ j, ∑ u : Kˣ, ∑ i, f (single i r (a i j*u)) (single r j (↑u⁻¹ : K))) =
      ∑ i, ∑ j, ∑ u : Kˣ, f (single i r (a i j*u)) (single r j (↑u⁻¹ : K)) from by
    rw [Finset.sum_comm (f := fun i j => ∑ u : Kˣ,
      f (single i r (a i j*u)) (single r j (↑u⁻¹ : K)))]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [shift]
  exact Finset.sum_comm

def matrix (K Z : Type*) [Field K] [Fintype K] [AddCommGroup Z] {n : ℕ} (r : Fin n) :
    Witness (Block (Fin n) K) Z where
  I := Fin n × Kˣ
  finite := inferInstance
  x i := single i.1 r (i.2 : K)
  y i := single r i.1 (↑i.2⁻¹ : K)
  mass := by
    rw [Fintype.sum_prod_type]
    simp only [weight,Finset.sum_neg_distrib]
    congr 1
    ext i j
    rw [Matrix.sum_apply,Finset.sum_eq_single i]
    · simp [Matrix.one_apply,Matrix.single_apply]
    · intro c _ h
      simp [h]
    · simp
  balance a f := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact balance f a r

end GI.Auxiliary.Radical.Diagonal

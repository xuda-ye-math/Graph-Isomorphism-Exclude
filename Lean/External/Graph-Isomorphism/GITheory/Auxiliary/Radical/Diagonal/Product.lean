module

public import GITheory.Auxiliary.Radical.Diagonal.Matrix

@[expose] public section

/-!
# Signed diagonals for all finite semisimple rings

Each matrix contribution is placed in its own factor. The decomposition
is used only to prove existence. Applications can solve linear equations
in the original algebra.
-/

noncomputable section

namespace GI.Auxiliary.Radical.Diagonal

open GI.FiniteAlgebra

universe u v

variable {C : Type u} [Ring C] {Z : Type v} [AddCommGroup Z]

variable {B : Type*} [Ring B]

def restrict (l : B →+ C) (f : C →+ C →+ Z) : B →+ B →+ Z :=
  AddMonoidHom.mk' (fun x => (f (l x)).comp l) fun x y =>
    AddMonoidHom.ext fun z => by simp

def transport {A : Type u} [Ring A] (e : C ≃+* A) (d : Witness C Z) : Witness A Z where
  I := d.I
  finite := d.finite
  x i := e (d.x i)
  y i := e (d.y i)
  mass := by simp_rw [← map_mul,← map_sum,d.mass,map_neg,map_one]
  balance a f := by
    obtain ⟨b,rfl⟩ := e.surjective a
    simp_rw [← map_mul]
    exact d.balance b (restrict e.toAddEquiv.toAddMonoidHom f)

variable {n : ℕ} {D : Fin n → Type u} [∀ i, Ring (D i)]

def inject (i : Fin n) : D i →+ ∀ j, D j :=
  AddMonoidHom.mk' (Pi.single i) (Pi.single_add i)

def product (d : ∀ i, Witness (D i) Z) : Witness (∀ i, D i) Z where
  I := Σ i, (d i).I
  finite := inferInstance
  x i := Pi.single i.1 ((d i.1).x i.2)
  y i := Pi.single i.1 ((d i.1).y i.2)
  mass := by
    rw [Fintype.sum_sigma]
    simp_rw [← Pi.single_mul]
    refine Eq.trans ?_ (Finset.univ_sum_single (-1 : ∀ i, D i))
    apply Finset.sum_congr rfl
    intro i _
    change ∑ j, inject i (_ * _) = inject i (-1 : D i)
    rw [← map_sum,(d i).mass]
  balance a f := by
    rw [Fintype.sum_sigma,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [← Pi.single_mul_right,← Pi.single_mul_left]
    exact (d i).balance (a i) (restrict (inject i) f)

theorem exists_witness (C : Type u) (Z : Type v) [Ring C] [Finite C] [IsSemisimpleRing C]
    [AddCommGroup Z] : Nonempty (Witness C Z) := by
  obtain ⟨n,K,m,hk,hf,hm,⟨e⟩⟩ := ring_blocks C
  let := fun i => Fintype.ofFinite (K i)
  exact ⟨transport e.symm (product fun i => matrix (K i) Z (0 : Fin (m i)))⟩

end GI.Auxiliary.Radical.Diagonal

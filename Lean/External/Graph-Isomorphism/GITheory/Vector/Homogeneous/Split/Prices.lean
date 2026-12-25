module

public import GITheory.Vector.Homogeneous.Split.Child
public import GITheory.Abelian.Preliminary.Ledger

@[expose] public section

/-!
# Exact charges for the block kernels

The charge depends on the dimension of the simple slice and the
cost of a field element. Multiplicity plays no role in the sum.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace Model

variable (D : Model ρ K) (S : System ρ K I) {Q : Type} [Group Q] (p : Types.Projection K Q)
  [Finite V]

theorem admissible [Finite F] {w : ℕ} (hw : Nat.card F ≤ 2^w) (i : I) :
    Preliminary.Admissible (S.J p i) (D.degree S i * w) := by
  have := D.finite
  apply Preliminary.admissible (D.faithful S p i) (D.simple_representation S p i)
  rw [Module.natCard_eq_pow_finrank (K := F),mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hw _

theorem total_price [Fintype I] [Nonempty I] (w : ℕ) :
    Preliminary.total (fun i => D.degree S i*w) = finrank F D.U*w := by
  obtain ⟨a⟩ := ‹Nonempty I›
  have he (i : I) : D.degree S i = D.degree S a :=
    (D.degree_eq S i).trans (D.degree_eq S a).symm
  unfold Preliminary.total
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← mul_assoc,← D.dimension S a]

end Model
end GI.Vector.Homogeneous.Split

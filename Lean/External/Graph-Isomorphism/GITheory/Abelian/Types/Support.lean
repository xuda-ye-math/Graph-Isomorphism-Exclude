module

public import GITheory.Abelian.Types.Layer

@[expose] public section

/-!
# The supporter inequalities of the homogeneous reduction

Summing first over the simple types bounds the charge at every local module.
Summing first over original slots gives the same number for each type.
All bounds use the original field dimensions, without counting a local
composition factor twice or replacing the dimension by a coordinate width.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    [Finite V] [Fintype I] (L : Layer σ ρ H I)

omit [Fintype I] in
theorem degree_le_piece (a : Index ρ H) [FiniteDimensional F M] (i : L.Support a) :
    degree a ≤ finrank F (L.piece i.val) :=
  i.property.bound

theorem degree_bound [FiniteDimensional F M] (a : Index ρ H) {w m : ℕ}
    (hm : ∀ i, finrank F (L.piece i) * w ≤ m) : degree a * w ≤ m := by
  obtain ⟨i,hi⟩ := L.source.support L.stable a
  exact (Nat.mul_le_mul_right w hi.bound).trans (hm i)

theorem incidence [Finite M] [Fintype (Index ρ H)] (hs : Semisimple ρ H) :
    ∑ a : Index ρ H, Nat.card (L.Support a) * degree a ≤
      ∑ i, finrank F (L.piece i) := by
  classical
  have he (a : Index ρ H) : Nat.card (L.Support a) * degree a =
      ∑ i, if Occurs σ (L.piece i) a then degree a else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,
      Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter]
  exact local_charge hs (L.stable i) _ (fun _ ha => (Finset.mem_filter.mp ha).2)

variable [H.Normal]

theorem charge [Finite M] (hs : ρ.Simple) (a : Index ρ H) :
    Nat.card (L.Support a) * Nat.card (Index ρ H) * degree a ≤
      ∑ i, finrank F (L.piece i) := by
  classical
  let _ := finite_index ρ H
  let _ := Fintype.ofFinite (Index ρ H)
  have he (b : Index ρ H) : Nat.card (L.Support b) * degree b =
      Nat.card (L.Support a) * degree a := by
    rw [L.support_card hs b a,degree_eq hs b a]
  have hc := L.incidence (semisimple_normal hs H)
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hc
  rw [Nat.card_eq_fintype_card (α := Index ρ H),mul_comm (Nat.card (L.Support a)),mul_assoc]
  exact hc

theorem weighted [Finite M] (hs : ρ.Simple) (a : Index ρ H) (w : ℕ) :
    Nat.card (L.Support a) * Nat.card (Index ρ H) * degree a * w ≤
      ∑ i, finrank F (L.piece i) * w := by
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right w (L.charge hs a)

end GI.Abelian.Types.Layer

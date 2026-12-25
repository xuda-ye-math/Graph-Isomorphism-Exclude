module

public import GITheory.Vector.Affine.Principal.SummandDegree
public import GITheory.Algebra.Finite.Scalar.Subspace

@[expose] public section

/-!
# Index of a label stabilizer

Transitivity makes the cardinal of the label set equal to the index.
All summands have the same dimension. The argument only needs the
upper bound on their total dimension.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open Solvable

theorem index_of_transitive {X : Type*} (τ : RightAction G X) (ht : τ.Transitive) (x : X) :
    (τ.stabilizer x).index = Nat.card X := by
  let H := τ.stabilizer x
  let f (q : G ⧸ H) := τ.act x q.out⁻¹
  have hi : Function.Injective f := by
    intro q r he
    have h : q.out⁻¹*r.out ∈ H := by
      change τ.act x (q.out⁻¹*r.out) = x
      rw [τ.act_mul,
        show τ.act x q.out⁻¹ = τ.act x r.out⁻¹ from he,τ.inv_act]
    exact (Quotient.out_eq q).symm.trans ((QuotientGroup.eq.mpr h).trans (Quotient.out_eq r))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨g,rfl⟩ := ht x y
    let q : G ⧸ H := ↑(g⁻¹)
    have hm : q.out⁻¹*g⁻¹ ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q)
    change τ.act x (q.out⁻¹*g⁻¹) = x at hm
    rw [τ.act_mul] at hm
    exact ⟨q,((τ.act_eq_iff x (f q) g).mpr hm).symm⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)

variable {B : Subalgebra F (End F V)} [Finite (Label B)]
    (h : ρ.Normalizes B) (b : Label B)

theorem part_index [FiniteDimensional F V] (hs : ρ.Simple) :
    (ρ.onLabels h |>.stabilizer b).index * finrank F (part b) ≤ finrank F V := by
  classical
  let _ := Fintype.ofFinite (Label B)
  have ht := ρ.labels_transitive h hs
  have he (c : Label B) : finrank F (part c) = finrank F (part b) := by
    obtain ⟨g,rfl⟩ := ht b c
    rw [part,← ρ.move_range h]
    exact ρ.map_dimension _ g
  have hr := parts_rank B
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hr
  rwa [index_of_transitive _ ht,Nat.card_eq_fintype_card]

theorem part_index_two [Nontrivial (Label B)] (hs : ρ.Simple) :
    2 ≤ (ρ.onLabels h |>.stabilizer b).index := by
  rw [index_of_transitive _ (ρ.labels_transitive h hs)]
  let _ := Fintype.ofFinite (Label B)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

end GI.FiniteAlgebra.LinearRight

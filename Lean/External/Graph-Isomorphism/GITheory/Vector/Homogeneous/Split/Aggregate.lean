module

public import GITheory.Vector.Homogeneous.Split.Rows
public import GITheory.Vector.Homogeneous.Split.Prices
public import GITheory.Abelian.Preliminary.Aggregate.Transport

@[expose] public section

/-!
# Transport of containing images on all preliminary coordinates

The pairs are isomorphic as the original kernel moves one block to any
other. For a synchronized group element, its individual row provides
the conjugation required by the split preliminary procedure.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace System

variable (S : System ρ K I) [K.Normal] {Q P : Type} [Group Q] [Group P] (p : Types.Projection K Q)
  (q : Types.Projection S.core P) (x y : V)

theorem pairs (D : Model ρ K) : Preliminary.Aggregate.Pairs (S.R p) := by
  intro i j
  obtain ⟨k,hk⟩ := D.transitive S i j
  obtain ⟨e,he⟩ := S.transport p (show S.τ.act i k.val = j from hk)
  refine ⟨e,le_antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨_,he u⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,rfl⟩ := (MulAut.conjNormal k.val⁻¹ : MulAut S.core).surjective u
  exact ⟨_,⟨v,rfl⟩,(he v).symm⟩


theorem transports_of_rows {N : Subgroup G} [N.Normal] {p' : Types.Projection N P}
    {A : p'.Rows I} {J : I → Type} [∀ i, Group (J i)] {R : ∀ i, Subgroup (J i)}
    (B : A.Factors (fun i => ↥(R i)))
    (h : ∀ (i j : I) (g : G), A.action.act i (p'.π g) = j →
      ∃ e : J j ≃* J i, ∀ u : N, (B.project i (MulAut.conjNormal g u)).val =
        e (B.project j u).val) :
    Preliminary.Aggregate.Transports (R := R) B.top B.product := by
  intro g i
  obtain ⟨z,rfl⟩ := B.denote_onto g
  obtain ⟨e,ht⟩ := h i (A.action.act i (A.outer z)) (A.atRow z i) (by rw [A.atRow_top])
  refine ⟨_,e,?_⟩
  intro u
  obtain ⟨f,rfl⟩ := B.insert_onto u
  rw [B.conjugate_insert,B.product_insert,B.product_insert]
  exact ht (f (A.action.act i (A.outer z)))

theorem transports : Preliminary.Aggregate.Transports (R := S.R p)
    (S.factors p q x y).top (S.factors p q x y).product :=
  transports_of_rows (A := S.rows q x y) (R := S.R p) (S.factors p q x y)
    (fun i _ g h => S.transport_back p ((S.rows_apply q x y i g).symm.trans h))

end System
end GI.Vector.Homogeneous.Split

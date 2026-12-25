module

public import GITheory.Position.Budget.Pure
public import GITheory.Position.Batches.Mixed.Split

@[expose] public section

/-!
# A pure permutation cover at the cost of the local orders

Two representatives with the same local tuple determine the same left
coset. This injection bounds the index even if the ambient group is
restricted. The algorithm itself can use right cosets by inversion.
-/

namespace GI.Position.Batches.Mixed.Layout

universe v

variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
  (A : Layout G X ι) (B : Finset X)

abbrev pure := pureBatch A.action B
abbrev pureSub := pureWithin A.action B

def localTuple (m : A.batch B) : ∀ i : B, A.locals (A.color i.val) :=
  fun i => ⟨m.val.val.base i.val,A.local_mem m.val i.val⟩

theorem coset_tuple :
    Function.Injective (fun q : A.batch B ⧸ A.pureSub B => A.localTuple B q.out) := by
  intro p q h
  have he : p.out⁻¹*q.out ∈ A.pureSub B := pure_same A.action B p.out q.out
    (fun i => congrArg (fun l => (l i).val) h)
  have hq := QuotientGroup.eq.mpr he
  exact (Quotient.out_eq p).symm.trans (hq.trans (Quotient.out_eq q))

noncomputable def localProduct := ∏ i : B, Nat.card (A.locals (A.color i.val))

theorem pure_index [Finite G] : (A.pureSub B).index ≤ A.localProduct B := by
  rw [Subgroup.index_eq_card]
  exact (Nat.card_le_card_of_injective _ (A.coset_tuple B)).trans Nat.card_pi.le

omit [DecidableEq X] in
theorem localProduct_le (ℓ : X → ℕ) (hl : ∀ i, Nat.card (A.locals (A.color i)) ≤ 2^ℓ i) :
    A.localProduct B ≤ 2^(∑ i ∈ B, ℓ i) := by
  rw [localProduct,Finset.prod_coe_sort B (fun i => Nat.card (A.locals (A.color i))),← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => hl i

end GI.Position.Batches.Mixed.Layout

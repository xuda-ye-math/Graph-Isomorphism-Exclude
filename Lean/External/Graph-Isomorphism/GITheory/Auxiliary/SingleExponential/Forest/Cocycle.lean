module

public import GITheory.Auxiliary.SingleExponential.Forest.Orbit

@[expose] public section

/-!
# Preserving a labeling on a moving family

A transition from one coordinate to another lies in a fixed group.
Its multiplication rule permits the same index estimate for full
transitions and for their signs.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv

variable {G A I : Type*} [Group G] [Group A] [Finite A] [Fintype I]

theorem preserve (H : Subgroup G) (τ : H →* Perm I)
    (c : H → I → A) (hm : ∀ g k i, c (g*k) i = c g (τ k i) * c k i) :
    ∃ K ≤ H, K.relIndex H ≤ Nat.card A ^ Fintype.card I ∧
      ∀ g : H, g.val ∈ K ↔ ∀ i, c g i = 1 := by
  have ho (i : I) : c 1 i = 1 := by
    have h := hm 1 1 i
    rw [one_mul,map_one,Perm.one_apply] at h
    exact mul_left_cancel ((mul_one (c 1 i)).trans h).symm
  let L : Subgroup H :=
    { carrier := {g | ∀ i, c g i = 1}
      one_mem' := ho
      mul_mem' := fun {g k} hg hk i => by rw [hm,hg _,hk _,one_mul]
      inv_mem' := fun {g} hg i => by
        have h := hm g g⁻¹ i
        rw [mul_inv_cancel,ho,hg _,one_mul] at h
        exact h.symm }
  refine ⟨L.map H.subtype,Subgroup.map_subtype_le L,?_,?_⟩
  · rw [Subgroup.relIndex,Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective,Subgroup.index_eq_card]
    let f (q : H ⧸ L) := c q.out⁻¹
    refine (Nat.card_le_card_of_injective f ?_).trans ?_
    · intro p q he
      have h : p.out⁻¹ * q.out ∈ L := by
        intro i
        change c p.out⁻¹ = c q.out⁻¹ at he
        rw [hm,he,← hm,inv_mul_cancel,ho]
      exact (Quotient.out_eq p).symm.trans ((QuotientGroup.eq.mpr h).trans (Quotient.out_eq q))
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α := I)]
  intro g
  exact ⟨fun ⟨k,hk,he⟩ => (H.subtype_injective he : k = g) ▸ hk,
    fun h => ⟨g,h,rfl⟩⟩

end GI.Auxiliary.SingleExponential.Forest

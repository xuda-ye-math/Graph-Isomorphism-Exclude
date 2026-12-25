module

public import GITheory.Position.Wreath
public import GITheory.Group.Services.Index

@[expose] public section

/-!
# Recovering a subgroup with a solvable quotient

Both the index and the precise denominator in the preimage are retained.
The size bound remains valid independently of the chosen chief series.
-/

noncomputable section
namespace GI.Position

universe u v

variable {S : Type u} [Group S] [Finite S]

theorem solvable_preimage (K : Subgroup S) [K.Normal] (c : CompositionChain (S ⧸ K)) :
    ∃ L : Subgroup S, K ≤ L ∧ Group.IsSolvable (L ⧸ K.subgroupOf L) ∧ L.index ≤ c.beta := by
  obtain ⟨H,hs,hi⟩ := c.exists_solvable
  let q := QuotientGroup.mk' K
  let f := q.subgroupComap H
  have he : f.ker = K.subgroupOf (H.comap q) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact ⟨fun h => (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val h),
      fun h => Subtype.ext ((QuotientGroup.eq_one_iff _).mpr h)⟩
  have hq := QuotientGroup.mk'_surjective K
  refine ⟨H.comap q, (QuotientGroup.ker_mk' K).symm.le.trans (q.ker_le_comap H), ?_, ?_⟩
  · let e := (QuotientGroup.quotientMulEquivOfEq he.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f (q.subgroupComap_surjective H hq))
    exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  · rwa [Subgroup.index_comap_of_surjective _ hq]

variable {X : Type v} [Fintype X] {D : Slots S X}

theorem LocalAction.solvable (R : LocalAction.{u,v,v} D)
    (hprim : PrimitiveOrder.{u,v} (Fintype.card X)) {t : ℕ} (ht : 0 < t)
    (hx : Fintype.card X ≤ 2^t) (hl : ∀ x, Nat.card (R.atSlot x).Q ≤ 2^t) :
    ∃ L : Subgroup S, D.kernel t ≤ L ∧ Group.IsSolvable (L ⧸ (D.kernel t).subgroupOf L) ∧
      L.index ≤ 2^(245*Fintype.card X) := by
  obtain ⟨c⟩ := CompositionChain.exists_for (S ⧸ D.kernel t)
  obtain ⟨L,hk,hs,hi⟩ := solvable_preimage _ c
  exact ⟨L,hk,hs,hi.trans (R.residual hprim ht hx hl c)⟩

theorem WreathAction.solvable {G : Type v} [Group G] (f : S →* Wreath G X)
    (hprim : PrimitiveOrder.{u,v} (Fintype.card X)) {t : ℕ}
    (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (WreathAction.localMap f x).range ≤ 2^t) :
    let K := (WreathAction.slots f).kernel t
    ∃ L : Subgroup S, K ≤ L ∧ Group.IsSolvable (L ⧸ K.subgroupOf L) ∧
      L.index ≤ 2^(245*Fintype.card X) :=
  (WreathAction.action f).solvable hprim ht hx hl

end GI.Position

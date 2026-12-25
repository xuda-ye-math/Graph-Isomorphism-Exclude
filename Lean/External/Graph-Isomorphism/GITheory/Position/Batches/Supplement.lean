module

public import GITheory.Position.Bound
public import GITheory.Group.Services.SolvableStep

@[expose] public section

/-!
# From a solvable quotient to a solvable subgroup covering the same cosets

Take the supplement inside the preimage returned by the index bound.
Its intersection with the kernel is nilpotent, and its quotient embeds
in the solvable quotient of the preimage. Thus the transport subgroup
itself is solvable. Its product with the kernel is exactly the preimage.
-/

namespace GI.Position.Batches

variable {S : Type*} [Group S] (K L : Subgroup S) [K.Normal]

theorem supplement_solvable (J : Subgroup L) (hs : Group.IsSolvable (L ⧸ K.subgroupOf L))
    (hn : Group.IsNilpotent (K.subgroupOf L ⊓ J : Subgroup L)) : Group.IsSolvable J := by
  let i := Subgroup.inclusion (show K.subgroupOf L ⊓ J ≤ J from inf_le_right)
  let p := QuotientGroup.mk' (K.subgroupOf L)
  apply Group.isSolvable_of_ker_le_range i (p.comp J.subtype)
  intro x hx
  have hk : x.val ∈ p.ker := hx
  rw [show p.ker = K.subgroupOf L from QuotientGroup.ker_mk' _] at hk
  exact ⟨⟨x.val,hk,x.property⟩,rfl⟩

omit [K.Normal] in
theorem supplement_eq (J : Subgroup L) (hk : K ≤ L) (he : J ⊔ K.subgroupOf L = ⊤) :
    K ⊔ J.map L.subtype = L := by
  have h := congrArg (Subgroup.map L.subtype) he
  rw [Subgroup.map_sup, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hk, sup_comm,
    Subgroup.map_top, Subgroup.subtype_range] at h
  exact h

theorem solvable_factor [Finite S] (hk : K ≤ L) (hs : Group.IsSolvable (L ⧸ K.subgroupOf L)) :
    ∃ T : Subgroup S, Group.IsSolvable T ∧ K ⊔ T = L := by
  obtain ⟨J,he,hn⟩ := Supplement.exists_supplement (K.subgroupOf L)
  have := supplement_solvable K L J hs hn
  exact ⟨J.map L.subtype,Group.isSolvable_of_surjective (L.subtype.subgroupMap_surjective J),
    supplement_eq K L J hk he⟩

universe v

variable [Finite S] {X G : Type v} [Fintype X] [Group G]

theorem factor_bound (f : S →* Wreath G X) {t : ℕ}
    (ht : 0 < t) (hx : Fintype.card X ≤ 2^t)
    (hl : ∀ x, Nat.card (WreathAction.localMap f x).range ≤ 2^t) :
    let N := (WreathAction.slots f).kernel t
    ∃ T : Subgroup S, Group.IsSolvable T ∧ (N ⊔ T).index ≤ 2^(245 * Fintype.card X) := by
  obtain ⟨L,hk,hs,hi⟩ := WreathAction.solvable_bound f ht hx hl
  obtain ⟨T,ht',he⟩ := solvable_factor _ L hk hs
  exact ⟨T,ht',he.symm ▸ hi⟩

end GI.Position.Batches

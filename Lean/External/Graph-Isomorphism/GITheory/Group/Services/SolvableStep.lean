module

public import GITheory.Group.Services.Supplement

@[expose] public section

/-!
# Lifting a solvable subgroup across a chief factor

Start with a preimage P containing the upper endpoint U. If its
image modulo U is solvable, the image modulo the lower endpoint B
has a solvable subgroup of index at most the order of U/B. For an
abelian chief factor the whole image modulo B is solvable.
-/

namespace GI

variable {G S : Type*} [Group G] [Group S]

namespace Supplement

theorem index_bound [Finite G] (K L : Subgroup G) [K.Normal] (he : L ⊔ K = ⊤) :
    L.index ≤ Nat.card K := by
  rw [L.index_eq_card]
  apply Nat.card_le_card_of_surjective (fun x : K => (QuotientGroup.mk x.val : G ⧸ L))
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  have hx : x ∈ K ⊔ L := by rw [sup_comm, he]; exact Subgroup.mem_top x
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  exact ⟨⟨a, ha⟩, (QuotientGroup.mk_mul_of_mem a hb).symm⟩

theorem solvable_lift [Finite G] (K : Subgroup G) [K.Normal] (p : G →* S)
    (hp : p.ker ≤ K) [Group.IsSolvable S] :
    ∃ L : Subgroup G, Group.IsSolvable L ∧ L.index ≤ Nat.card K := by
  obtain ⟨L, he, hn⟩ := exists_supplement K
  refine ⟨L, ?_, index_bound K L he⟩
  let i := Subgroup.inclusion (show K ⊓ L ≤ L from inf_le_right)
  apply Group.isSolvable_of_ker_le_range i (p.comp L.subtype)
  intro x hx
  exact ⟨⟨x.val, hp hx, x.property⟩, rfl⟩

end Supplement

namespace ChiefStep

variable {B U : Subgroup G} [B.Normal] [U.Normal]

open scoped Classical in
noncomputable def price (B U : Subgroup G) [B.Normal] : ℕ :=
  if IsMulCommutative (sectionGroup B U) then 1 else Nat.card (sectionGroup B U)

/-- The map from the image modulo B to the image modulo U. -/
def project (h : ChiefStep B U) (P : Subgroup G) : sectionGroup B P →* sectionGroup U P :=
  let q := QuotientGroup.map B U (MonoidHom.id G) h.strict.le
  (q.comp (sectionGroup B P).subtype).codRestrict _ (by
    intro y
    obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp y.property
    exact ⟨x, hx, by rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ← he]; rfl⟩)

theorem project_ker (h : ChiefStep B U) (P : Subgroup G) :
    (h.project P).ker ≤ (sectionGroup B U).subgroupOf (sectionGroup B P) := by
  intro y hy
  let q := QuotientGroup.map B U (MonoidHom.id G) h.strict.le
  have he : q y.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
  obtain ⟨x, _, hx⟩ := Subgroup.mem_map.mp y.property
  rw [← hx] at he
  exact ⟨x, (QuotientGroup.eq_one_iff x).mp he, hx⟩

theorem solvable_mod_lower [Finite G] (h : ChiefStep B U) (P : Subgroup G) (hle : U ≤ P)
    [Group.IsSolvable (sectionGroup U P)] :
    ∃ L : Subgroup (sectionGroup B P), Group.IsSolvable L ∧ L.index ≤ price B U := by
  have := section_normal (B := B) (U := U)
  let K := (sectionGroup B U).subgroupOf (sectionGroup B P)
  let e : K ≃* sectionGroup B U := Subgroup.subgroupOfEquivOfLe (Subgroup.map_mono hle)
  rw [price]
  split
  · have : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective
      (f := e.toMonoidHom) e.injective
    have : Group.IsSolvable (sectionGroup B P) :=
      Group.isSolvable_of_ker_le_range K.subtype (h.project P)
        (by rw [Subgroup.subtype_range]; exact h.project_ker P)
    exact ⟨⊤, inferInstance, Subgroup.index_top.le⟩
  · rw [← Nat.card_congr e.toEquiv]
    exact Supplement.solvable_lift K (h.project P) (h.project_ker P)

theorem solvable_step [Finite G] (h : ChiefStep B U) (P : Subgroup G) (hle : U ≤ P)
    [Group.IsSolvable (sectionGroup U P)] :
    ∃ D : Subgroup G, B ≤ D ∧ D ≤ P ∧ Group.IsSolvable (sectionGroup B D) ∧
      D.index ≤ price B U * P.index := by
  obtain ⟨L, hs, hi⟩ := h.solvable_mod_lower P hle
  let q := QuotientGroup.mk' B
  let A := sectionGroup B P
  let E := L.map A.subtype
  let D := E.comap q
  have hk : q.ker = B := QuotientGroup.ker_mk' _
  have hp : q.ker ≤ P := hk.le.trans (h.strict.le.trans hle)
  refine ⟨D, hk.symm.le.trans (q.ker_le_comap E), ?_, ?_, ?_⟩
  · exact (Subgroup.comap_mono (f := q) (Subgroup.map_subtype_le L)).trans
      (Subgroup.comap_map_eq_self hp).le
  · change Group.IsSolvable ((E.comap q).map q)
    rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective B)]
    exact Group.isSolvable_of_surjective (A.subtype.subgroupMap_surjective L)
  · have ha : A.index = P.index := by
      change (P.map q).index = _
      rw [Subgroup.index_map, sup_eq_left.mpr hp,
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective B), Subgroup.index_top, mul_one]
    change ((L.map A.subtype).comap q).index ≤ _
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective B),
      Subgroup.index_map_subtype, ha]
    exact Nat.mul_le_mul_right _ hi

end ChiefStep

end GI

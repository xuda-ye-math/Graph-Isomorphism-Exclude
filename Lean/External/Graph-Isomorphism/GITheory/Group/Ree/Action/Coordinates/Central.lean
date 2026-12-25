module

public import GITheory.Group.Ree.Action.Coordinates.Series

@[expose] public section

/-!
# Centralizers in the Ree unipotent subgroup

The pairing of the first and second coordinates in the commutator is
field multiplication. This identifies the center of the unipotent
group and the centralizer of its abelian subgroup.
-/

namespace GI.Ree

open scoped commutatorElement

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

instance V_abelian (hπ : Twist π) : IsMulCommutative (V hπ) := by
  apply isMulCommutative_iff.mpr
  rintro ⟨_,y,z,rfl⟩ ⟨_,t,b,rfl⟩
  apply Subtype.ext
  change shift π 0 y z * shift π 0 t b = shift π 0 t b * shift π 0 y z
  rw [shift_mul_V hπ,shift_mul_V hπ,add_comm y t,add_comm z b]

instance Z_abelian (π : F ≃+* F) : IsMulCommutative (Z π) := by
  apply isMulCommutative_iff.mpr
  rintro ⟨_,z,rfl⟩ ⟨_,b,rfl⟩
  apply Subtype.ext
  change shift π 0 0 z * shift π 0 0 b = shift π 0 0 b * shift π 0 0 z
  rw [shift_root_add,shift_root_add,add_comm z b]

theorem shift_commutator_V (hπ : Twist π) (x y z t b : F) :
    ⁅shift π x y z, shift π 0 t b⁆ = shift π 0 0 (x*t) := by
  rw [commutatorElement_def,shift_commute_V hπ,← mul_assoc,mul_inv_cancel_right,
    mul_inv_cancel_right]

theorem commutator_U_V (hπ : Twist π) : ⁅U hπ,V hπ⁆ = Z π := by
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    rintro _ ⟨x,y,z,rfl⟩ _ ⟨t,b,rfl⟩
    rw [shift_commutator_V hπ]
    exact shift_mem_Z π _
  rintro _ ⟨z,rfl⟩
  have h := Subgroup.commutator_mem_commutator (shift_mem_U hπ 1 0 0) (shift_mem_V hπ z 0)
  rwa [shift_commutator_V hπ,one_mul] at h

theorem mem_V_iff_commute (hπ : Twist π) {g : group π} (hg : g ∈ U hπ) :
    g ∈ V hπ ↔ ∀ a ∈ V hπ, a * g = g * a := by
  constructor
  · exact fun hv _ ha => setLike_mul_comm ha hv
  obtain ⟨x,y,z,rfl⟩ := (mem_U hπ g).mp hg
  intro hc
  have he := commutatorElement_eq_one_iff_mul_comm.mpr (hc _ (shift_mem_V hπ 1 0)).symm
  rw [shift_commutator_V hπ,mul_one,← shift_zero π] at he
  rw [(shift_injective π he).2.2]
  exact shift_mem_V hπ _ _

theorem mem_Z_iff_commute (hπ : Twist π) {g : group π} (hg : g ∈ U hπ) :
    g ∈ Z π ↔ ∀ a ∈ U hπ, a * g = g * a := by
  constructor
  · rintro ⟨b,rfl⟩ _ ⟨x,y,z,rfl⟩
    exact shift_commute_Z hπ x y z b
  intro hc
  have hv := (mem_V_iff_commute hπ hg).mpr fun a ha => hc a (V_le_U hπ ha)
  obtain ⟨y,z,rfl⟩ := (mem_V hπ g).mp hv
  have he := commutatorElement_eq_one_iff_mul_comm.mpr (hc _ (shift_mem_U hπ 1 0 0))
  rw [shift_commutator_V hπ,one_mul,← shift_zero π] at he
  rw [(shift_injective π he).2.2]
  exact shift_mem_Z π _

theorem center_U (hπ : Twist π) :
    U hπ ⊓ Subgroup.centralizer (U hπ : Set (group π)) = Z π := by
  ext g
  rw [Subgroup.mem_inf,Subgroup.mem_centralizer_iff]
  refine ⟨fun h => (mem_Z_iff_commute hπ h.1).mpr h.2,fun h => ?_⟩
  have hg := V_le_U hπ (Z_le_V hπ h)
  exact ⟨hg,(mem_Z_iff_commute hπ hg).mp h⟩

end GI.Ree

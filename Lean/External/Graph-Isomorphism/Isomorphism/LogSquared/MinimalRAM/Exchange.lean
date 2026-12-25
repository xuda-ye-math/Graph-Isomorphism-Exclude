module

public import GITheory.Group.Services.Exchange

@[expose] public section

/-! # Lowering the denominator through a single chief factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open scoped _root_.Classical



open Subgroup GI.ChiefStep
variable {G : Type} [Group G]
    {D M J B : Subgroup G} [D.Normal] [M.Normal] [J.Normal] [B.Normal]

theorem derived (h : Group.IsPerfect (sectionGroup D M))
    (hd : D ≤ B) (a : IsMulCommutative (sectionGroup B J)) :
    ⁅M ⊔ J,M ⊔ J⁆ ⊔ B = M ⊔ B := by
  have h1 : M ≤ ⁅M,M⁆ ⊔ D := by
    let p := QuotientGroup.mk' D
    have e : (⁅M,M⁆).map p = M.map p := by
      rw [map_commutator,commutator_eq_self]
    have he := le_comap_map p M
    rwa [← e,comap_map_eq,show p.ker = D from QuotientGroup.ker_mk' D] at he
  have h2 : ⁅J,J⁆ ≤ B := by
    have z := commutator_le_ker (P := J) (QuotientGroup.mk' B) le_rfl a
    rwa [QuotientGroup.ker_mk'] at z
  apply le_antisymm
  · rw [commutator_sup_right,commutator_sup_left,commutator_sup_left]
    exact sup_le (sup_le
      (sup_le ((commutator_le_inf M M).trans (inf_le_left.trans le_sup_left))
        ((commutator_le_inf M J).trans (inf_le_left.trans le_sup_left)))
      (sup_le ((commutator_le_inf J M).trans (inf_le_right.trans le_sup_left))
        (h2.trans le_sup_right))) le_sup_right
  · exact sup_le (h1.trans (sup_le_sup (commutator_mono le_sup_left le_sup_left) hd))
      le_sup_right

omit [M.Normal] in
theorem exchange (l : List G) (f : G → G) (h : listGroup l = M ⊔ J) (hB : B ≤ J)
    (hm : M ⊓ J ≤ B) (hf : ∀ x, f x ∈ J)
    (hc : ∀ x ∈ M ⊔ J, x * (f x)⁻¹ ∈ M ⊔ B) :
    listGroup (l.map fun x => x * (f x)⁻¹) ⊔ B = M ⊔ B := by
  let L := listGroup (l.map fun x => x * (f x)⁻¹)
  have le : L ≤ M ⊔ B := by
    unfold L listGroup
    rw [closure_le]
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hc _ (h ▸ (show x ∈ listGroup l from subset_closure hx))
  have t : listGroup l ≤ L ⊔ J := by
    unfold listGroup
    rw [closure_le]
    intro x hx
    exact mem_sup_of_normal_right.mpr ⟨_,subset_closure
      (List.mem_map_of_mem (f := fun x => x * (f x)⁻¹) hx),_,hf x,inv_mul_cancel_right _ _⟩
  refine le_antisymm (sup_le le le_sup_right) (sup_le ?_ le_sup_right)
  intro x hx
  rw [h] at t
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup_of_normal_right.mp (t ((show M ≤ M ⊔ J from le_sup_left) hx))
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp (le hu)
  have hmem : b * v ∈ M := (M.mul_mem_cancel_left ha).mp (mul_assoc a b v ▸ hx)
  have hmul := hm (show b * v ∈ M ⊓ J from ⟨hmem,J.mul_mem (hB hb) hv⟩)
  exact mem_sup_of_normal_right.mpr ⟨_,hu,_,(B.mul_mem_cancel_left hb).mp hmul,rfl⟩

end GI.LogSquared.MinimalRAM
end

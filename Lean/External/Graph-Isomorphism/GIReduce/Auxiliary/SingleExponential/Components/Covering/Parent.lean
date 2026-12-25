module

public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Fibers

@[expose] public section

/-!
# Extending the cover over all parents

The local search takes place in a parent stabilizer. Its subgroup
still acts on the original letters. Regard it as a subgroup of the
overgroup to get a single transitive list of indices over all parents.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

open GI.Position.Batches

variable {G X Y : Type*} [Group G] (ρ : RightAction G X) (z : X) (J : Subgroup G)

section

variable (σ : RightAction G Y) (w : Y)

def parent (i : G ⧸ J) := σ.act w i.out⁻¹

theorem parent_at (h : J ≤ σ.stabilizer w) (g : G) :
    parent J σ w (atCoset J g) = σ.act w g := by
  let i := atCoset J g
  have e : atCoset J i.out⁻¹ = atCoset J g := by
    rw [atCoset,cosets_apply,inv_inv,QuotientGroup.out_eq']
  have a := h ((cosets_iff J _ _).mp e)
  rw [RightAction.mem_stabilizer,σ.act_mul] at a
  exact ((σ.act_eq_iff _ _ _).mpr a).symm

theorem parent_move (h : J ≤ σ.stabilizer w) (i : G ⧸ J) (g : G) :
    parent J σ w ((cosets J).act i g) = σ.act (parent J σ w i) g := by
  obtain ⟨a,rfl⟩ := reaches_coset J i
  rw [move_index,parent_at J σ w h,parent_at J σ w h,σ.act_mul]

variable (c : X → Y) (hc : ∀ x g, c (ρ.act x g) = σ.act (c x) g)

include hc in
theorem stabilizer_le : ρ.stabilizer z ≤ σ.stabilizer (c z) := by
  intro g hg
  rw [RightAction.mem_stabilizer,← hc,show ρ.act z g = z from hg]

include hc in
theorem same_parent (h : J ≤ σ.stabilizer (c z)) {i : G ⧸ J} {x : X}
    (hx : x ∈ fiber ρ z J i) : c x = parent J σ (c z) i := by
  obtain ⟨g,rfl,rfl⟩ := hx
  rw [hc,parent_at J σ _ h]

end

section

variable {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (hi : Function.Injective π)
    (K H : Subgroup G) {R : ℕ} (hr : R ≤ K.relIndex H)

abbrev localGroup : Subgroup H :=
  chosen (π.comp H.subtype) (K.subgroupOf H) (hi.comp H.subtype_injective) hr

abbrev globalGroup : Subgroup G := (localGroup π hi K H hr).map H.subtype

theorem global_le : globalGroup π hi K H hr ≤ H := by
  rintro _ ⟨g,_,rfl⟩
  exact g.property

theorem global_lower : R * H.index ≤ (globalGroup π hi K H hr).index := by
  rw [globalGroup,Subgroup.index_map_subtype]
  exact Nat.mul_le_mul_right _ (reaches _ _ _ _)

theorem global_width (hR : 1 ≤ R) :
    (globalGroup π hi K H hr).index ≤ max 1 (s^2) * R * H.index := by
  rw [globalGroup,Subgroup.index_map_subtype]
  exact Nat.mul_le_mul_right _ (width _ _ _ _ hR)

theorem global_mass (hk : K ≤ H) :
    K.relIndex (globalGroup π hi K H hr) * (globalGroup π hi K H hr).index ≤ 2^s * K.index := by
  rw [globalGroup,Subgroup.index_map_subtype,← Subgroup.relIndex_comap,← mul_assoc]
  have h := mass (π.comp H.subtype) (K.subgroupOf H) (hi.comp H.subtype_injective) hr
  refine (Nat.mul_le_mul_right H.index h).trans ?_
  change 2 ^ s * K.relIndex H * H.index ≤ _
  rw [mul_assoc,Subgroup.relIndex_mul_index hk]

end

end GI.Auxiliary.SingleExponential.Components.Covering

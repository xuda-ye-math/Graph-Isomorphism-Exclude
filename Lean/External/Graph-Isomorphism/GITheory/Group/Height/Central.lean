module

public import GITheory.Group.Height.Layer

@[expose] public section

/-!
# Central extensions of layers

A central extension of a layer remains a layer after dividing out
its full center. A direct product of normal layers is another layer.
-/

namespace GI.Height

universe u

open Function Subgroup

variable {G H : Type u} [Group G] [Group H]

theorem Layer.sup {A B : Subgroup G} [A.Normal] [B.Normal] (ha : Layer A)
    (hb : Layer B) (hd : Disjoint A B) : Layer (A ⊔ B : Subgroup G) := by
  have hc : A ≤ centralizer (B : Set G) :=
    commutator_eq_bot_iff_le_centralizer.mp
      (bot_unique ((commutator_le_inf A B).trans hd.le_bot))
  let f : A × B →* G :=
    { toFun := fun t => t.1.val * t.2.val
      map_one' := one_mul _
      map_mul' := by
        intro p q
        change p.1.val * q.1.val * (p.2.val * q.2.val) = p.1.val * p.2.val * (q.1.val * q.2.val)
        rw [mul_assoc,mul_assoc,← mul_assoc q.1.val,
          ← mem_centralizer_iff.mp (hc q.1.property) p.2.val p.2.property,mul_assoc] }
  have hi : Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply bot_unique
    rintro ⟨a,b⟩ h
    have he : a.val * b.val = 1 := h
    have ha : a.val = 1 := disjoint_def.mp hd a.property
      ((eq_inv_of_mul_eq_one_left he).symm ▸ B.inv_mem b.property)
    rw [ha,one_mul] at he
    exact mem_bot.mpr (Prod.ext (Subtype.ext ha) (Subtype.ext he))
  have hr : f.range = A ⊔ B := by
    ext x
    rw [mem_sup_of_normal_right]
    exact ⟨fun ⟨y,hy⟩ => ⟨_,y.1.property,_,y.2.property,hy⟩,
      fun ⟨a,ha,b,hb,he⟩ => ⟨(⟨a,ha⟩,⟨b,hb⟩),he⟩⟩
  exact (ha.prod hb).equiv ((MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hr))

def CentralLayer (G : Type u) [Group G] : Prop :=
  ∃ (H : Type u) (_ : Group H) (p : G →* H), Surjective p ∧ p.ker ≤ center G ∧ Layer H

namespace CentralLayer

theorem of_layer (h : Layer G) : CentralLayer G := by
  refine ⟨G,inferInstance,MonoidHom.id _,surjective_id,?_,h⟩
  rw [(MonoidHom.id G).ker_eq_bot_iff.mpr injective_id]
  exact bot_le

theorem quotient (h : CentralLayer G) (q : G →* H) (hq : Surjective q)
    (he : q.ker = center G) : Layer H := by
  obtain ⟨T,_,p,hp,hk,ht⟩ := h
  obtain ⟨f,hf⟩ := Simple.descend p hp q (hk.trans he.ge)
  apply ht.central f
  · intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨p x,hf x⟩
  intro y hy
  obtain ⟨a,rfl⟩ := hp y
  have hz : a ∈ center G := he ▸ MonoidHom.mem_ker.mpr
    ((hf a).symm.trans (MonoidHom.mem_ker.mp hy))
  apply mem_center_iff.mpr
  intro z
  obtain ⟨b,rfl⟩ := hp z
  rw [← map_mul,← map_mul,mem_center_iff.mp hz b]

theorem center_image {K : Subgroup G} (h : CentralLayer K) (q : G →* H)
    (he : q.ker = K ⊓ centralizer (K : Set G)) : Layer (K.map q) := by
  apply h.quotient _ (q.subgroupMap_surjective K)
  ext x
  have hk : x ∈ (q.subgroupMap K).ker ↔ x.val ∈ q.ker :=
    ⟨fun h => congrArg Subtype.val (MonoidHom.mem_ker.mp h),
      fun h => MonoidHom.mem_ker.mpr (Subtype.ext h)⟩
  rw [hk,he,mem_inf,mem_centralizer_iff,mem_center_iff]
  exact ⟨fun ⟨_,h⟩ y => Subtype.ext (h _ y.property),
    fun h => ⟨x.property,fun y hy => congrArg Subtype.val (h ⟨y,hy⟩)⟩⟩

end CentralLayer
end GI.Height


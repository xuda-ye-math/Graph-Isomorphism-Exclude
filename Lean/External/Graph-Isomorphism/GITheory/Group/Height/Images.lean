module

public import GITheory.Group.Height.Layer

@[expose] public section

/-!
# Normal subgroups and quotients of layers

A normal subgroup is separated by restricting the simple quotients.
For an ambient quotient, a coordinate meeting the kernel can be
removed from the source without changing the image. If no coordinate
meets it, all simple tests descend.
-/

namespace GI.Height.Layer

universe u

open Function Subgroup

variable {G H : Type u} [Group G] [Group H]

theorem normal (h : Layer G) (N : Subgroup G) [hn : N.Normal] : Layer N := by
  intro x hx hd
  apply Subtype.ext
  change x.val = 1
  apply h
  · exact Subgroup.map_derivedSeries_le_derivedSeries N.subtype 1 ⟨x,hx,rfl⟩
  intro T _ _ _ p hp
  rcases (hn.map p hp).eq_bot_or_eq_top with he|he
  · exact (N.map_eq_bot_iff.mp he) x.property
  apply hd T (p.comp N.subtype)
  intro t
  obtain ⟨y,hy,he⟩ := (show t ∈ N.map p from he.symm ▸ mem_top _)
  exact ⟨⟨y,hy⟩,he⟩

theorem descend (h : Layer G) (f : G →* H) (hf : Surjective f)
    (hk : ∀ (T : Type u) [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
      (p : G →* T), Surjective p → f.ker ≤ p.ker) : Layer H := by
  intro y hy hd
  have he : (_root_.commutator G).map f = _root_.commutator H := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hf,commutator_def]
  rw [← he] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  suffices x = 1 by rw [this,map_one]
  apply h x hx
  intro T _ _ _ p hp
  obtain ⟨q,hq⟩ := Simple.descend f hf p (hk T p hp)
  exact (hq x).symm.trans (hd T q fun t => by
    obtain ⟨g,rfl⟩ := hp t
    exact ⟨f g,hq g⟩)

theorem image {G : Type u} [Group G] [Finite G] (h : Layer G) (f : G →* H)
    (hf : Surjective f) : Layer H := by
  by_cases hk : ∀ (T : Type u) [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
      (p : G →* T), Surjective p → f.ker ≤ p.ker
  · exact h.descend f hf hk
  push Not at hk
  obtain ⟨T,_,_,_,p,hp,hk⟩ := hk
  have hu := (f.normal_ker.map p hp).eq_bot_or_eq_top.resolve_left (mt (Subgroup.map_eq_bot_iff _).mp hk)
  have hs : Surjective (f.comp p.ker.subtype) := by
    intro y
    obtain ⟨g,rfl⟩ := hf y
    obtain ⟨a,ha,he⟩ := (show p g ∈ f.ker.map p from hu.symm ▸ mem_top _)
    have hw : g*a⁻¹ ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    refine ⟨⟨_,hw⟩,?_⟩
    change f (g*a⁻¹) = f g
    rw [map_mul,map_inv,MonoidHom.mem_ker.mp ha,inv_one,mul_one]
  have hnt : p.ker ≠ ⊤ := fun he => top_ne_bot ((MonoidHom.range_eq_top.mpr hp).symm.trans
    (MonoidHom.range_eq_bot_iff.mpr (MonoidHom.ker_eq_top_iff.mp he)))
  exact image (h.normal p.ker) _ hs
termination_by Nat.card G
decreasing_by simpa using card_lt_of_lt (lt_top_iff_ne_top.mpr hnt)

end GI.Height.Layer


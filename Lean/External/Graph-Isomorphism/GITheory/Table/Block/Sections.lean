module

public import GITheory.Table.Block.Solvable
public import GITheory.Table.Layer
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Which groups can occur on a hierarchy?

Going to an invariant set or to a quotient kills part of the original
row action. The action within a parent is a section of the row image,
since it also restricts to the setwise stabilizer. The kernel acting
trivially on all rows need satisfy no auxiliary structural assumption.
-/

namespace GI

namespace IsSection

variable {G H K : Type*} [Group G] [Group H] [Group K]

theorem of_ker_le (i : K →* G) (f : K →* H) (hf : Function.Surjective f)
    (hk : i.ker ≤ f.ker) : IsSection G H := by
  obtain ⟨u, hu, _⟩ := Simple.descend_range i f hf hk
  exact ⟨_, u, hu⟩

theorem nilpotent [Group.IsNilpotent G] (h : IsSection G H) : Group.IsNilpotent H := by
  obtain ⟨K, f, hf⟩ := h
  exact Group.nilpotent_of_surjective f hf

theorem solvable [Group.IsSolvable G] (h : IsSection G H) : Group.IsSolvable H := by
  obtain ⟨K, f, hf⟩ := h
  exact Group.isSolvable_of_surjective hf

theorem card_le [Finite G] (h : IsSection G H) : Nat.card H ≤ Nat.card G := by
  obtain ⟨K, f, hf⟩ := h
  exact le_trans (Nat.card_le_card_of_surjective f hf) (Subgroup.card_le_card_group K)

end IsSection

namespace Tables

variable {G X : Type} [Group G] {ρ : RightAction G X}

theorem Roster.section_image [DecidableEq X] (p : Roster ρ) :
    IsSection ρ.toPerm.range p.action.toPerm.range := by
  apply IsSection.of_ker_le ρ.toPerm.rangeRestrict _ p.action.toPerm.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_rangeRestrict]
  intro g hg
  apply (p.action.ker_iff_fixed g).mpr
  intro i
  exact p.injective ((p.equivariant i g).trans ((ρ.ker_iff_fixed g).mp hg _))

namespace Layer

variable {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ)

include p in
theorem parent_section : IsSection ρ.toPerm.range σ.toPerm.range := by
  apply IsSection.of_ker_le ρ.toPerm.rangeRestrict _ σ.toPerm.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_rangeRestrict]
  intro g hg
  apply (σ.ker_iff_fixed g).mpr
  intro i
  obtain ⟨x, rfl⟩ := p.covers i
  rw [← p.respects, (ρ.ker_iff_fixed g).mp hg]

theorem child_section (a : Fin m) :
    IsSection ρ.toPerm.range (p.children a).action.toPerm.range := by
  apply IsSection.of_ker_le (ρ.toPerm.rangeRestrict.comp (σ.stabilizer a).subtype)
    _ (p.children a).action.toPerm.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict]
  intro g hg
  have h : g.val ∈ ρ.toPerm.rangeRestrict.ker := hg
  rw [MonoidHom.ker_rangeRestrict] at h
  apply ((p.children a).action.ker_iff_fixed g).mpr
  intro i
  exact (p.children a).injective (((p.children a).equivariant i g).trans
    ((ρ.ker_iff_fixed g.val).mp h _))

end Layer

end Tables

end GI

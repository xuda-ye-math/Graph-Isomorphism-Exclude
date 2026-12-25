module

public import GITheory.Position.Batches.Positions

@[expose] public section

/-!
# The pure permutation subgroup on a batch

Remove the local maps before calling auxiliary transport. The remaining
group embeds in the permutation group on the batch. No decomposition
of this permutation group into smaller factors is necessary.
-/

namespace GI.Position.Batches

universe v

variable {H : Type*} {G X : Type v} [Group H] [Group G] (w : H →* Wreath G X)
    (B : Finset X)

def pureBatch : Subgroup H where
  carrier := {g | g ∈ withinBatch w B ∧ ∀ i, (w g).base i = 1}
  one_mem' := ⟨Subgroup.one_mem _,by simp⟩
  mul_mem' {g h} hg hh := ⟨Subgroup.mul_mem _ hg.1 hh.1,by
    intro i
    rw [map_mul,Wreath.mul_base,hg.2,hh.2,one_mul]⟩
  inv_mem' {g} hg := ⟨Subgroup.inv_mem _ hg.1,by
    intro i
    rw [map_inv,Wreath.inv_base,hg.2,inv_one]⟩

theorem pure_le : pureBatch w B ≤ withinBatch w B := fun _ h => h.1

def permutation : pureBatch w B →* Equiv.Perm B :=
  (Wreath.projection G B).comp ((trim w B).comp (Subgroup.inclusion (pure_le w B)))

theorem permutation_injective (hw : Function.Injective w) :
    Function.Injective (permutation w B) := by
  intro g h he
  apply Subgroup.inclusion_injective (pure_le w B)
  apply trim_injective w B hw
  exact Wreath.ext (funext (fun i => (g.property.2 i.val).trans (h.property.2 i.val).symm)) he

abbrev pureWithin := (pureBatch w B).comap (withinBatch w B).subtype

theorem pureWithin_iff (g : withinBatch w B) :
    g ∈ pureWithin w B ↔ ∀ i : B, (w g.val).base i.val = 1 := by
  refine ⟨fun h i => h.2 _,fun h => ⟨g.property,?_⟩⟩
  intro i
  by_cases hi : i ∈ B
  · exact h ⟨i,hi⟩
  · exact ((within_iff w B _).mp g.property i hi).2

theorem pure_same (g h : withinBatch w B)
    (he : ∀ i : B, (w g.val).base i.val = (w h.val).base i.val) :
    g⁻¹*h ∈ pureWithin w B := by
  rw [pureWithin_iff]
  intro i
  rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,Wreath.mul_base,Wreath.inv_base,
    Wreath.inv_outer,inv_inv]
  have hi := (moved_mem w B g i.val).mpr i.property
  rw [he ⟨_,hi⟩,inv_mul_cancel]

end GI.Position.Batches

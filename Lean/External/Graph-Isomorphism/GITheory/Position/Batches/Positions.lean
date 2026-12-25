module

public import GITheory.Position.Batches.Terminal
public import GITheory.Position.Wreath

@[expose] public section

/-!
# Restricting a supported element to its batch

The batch group is the subgroup of elements fixing every outside
position trivially. Restriction retains exactly the coordinates on the
batch. It is faithful even if some or all local groups are trivial.
-/

namespace GI.Position.Batches

open WreathAction

universe v

variable {H : Type*} [Group H] {G X : Type v} [Group G] (w : H →* Wreath G X)

def subsets : RightAction H (Finset X) where
  act I g := I.map ((w g).outer⁻¹).toEmbedding
  act_one I := by
    ext i
    simp
    rfl
  act_mul I g h := by
    ext i
    simp only [map_mul,Wreath.mul_outer,mul_inv_rev,Finset.map_map,Finset.mem_map,
      Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.Perm.mul_apply]

theorem subsets_mem (I : Finset X) (g : H) (i : X) :
    i ∈ (subsets w).act I g ↔ (w g).outer i ∈ I := by
  change i ∈ I.map ((w g).outer⁻¹).toEmbedding ↔ _
  rw [Finset.mem_map]
  simp only [Equiv.coe_toEmbedding, Equiv.Perm.inv_eq_iff_eq,exists_eq_right]

abbrev withinBatch (B : Finset X) := inside (slots w) B

variable (B : Finset X)

theorem within_iff (g : H) : g ∈ withinBatch w B ↔
    ∀ i ∉ B, (w g).outer i = i ∧ (w g).base i = 1 := by
  change (∀ i ∉ B, g ∈ idle w i) ↔ _
  simp only [idle_iff]

theorem moved_mem (g : withinBatch w B) (i : X) : (w g.val).outer i ∈ B ↔ i ∈ B := by
  constructor
  · intro h
    by_contra hn
    exact hn (((within_iff w B g.val).mp g.property i hn).1 ▸ h)
  · intro h
    by_contra hn
    have he := ((within_iff w B g.val).mp g.property _ hn).1
    exact hn (((w g.val).outer.injective he).symm ▸ h)

theorem within_fixed {g : H} (hg : g ∈ withinBatch w B) : (subsets w).act B g = B := by
  ext i
  exact (subsets_mem w B g i).trans (moved_mem w B ⟨g,hg⟩ i)

def trim : withinBatch w B →* Wreath G B where
  toFun g := ⟨fun i => (w g.val).base i.val,(w g.val).outer.subtypePerm (moved_mem w B g)⟩
  map_one' := by
    apply Wreath.ext
    · funext i
      simp
    · ext i
      simp
  map_mul' g h := by
    apply Wreath.ext
    · funext i
      simp only [Subgroup.coe_mul,map_mul,Wreath.mul_base]
      rfl
    · ext i
      simp
      rfl

theorem trim_injective (hw : Function.Injective w) : Function.Injective (trim w B) := by
  intro g h e
  apply Subtype.ext
  apply hw
  apply Wreath.ext
  · funext i
    by_cases hi : i ∈ B
    · exact congrArg (fun z => z.base ⟨i,hi⟩) e
    · exact (((within_iff w B g.val).mp g.property i hi).2).trans
        (((within_iff w B h.val).mp h.property i hi).2).symm
  · apply Equiv.Perm.ext
    intro i
    by_cases hi : i ∈ B
    · exact congrArg (fun z => (z.outer ⟨i,hi⟩).val) e
    · exact (((within_iff w B g.val).mp g.property i hi).1).trans
        (((within_iff w B h.val).mp h.property i hi).1).symm

end GI.Position.Batches

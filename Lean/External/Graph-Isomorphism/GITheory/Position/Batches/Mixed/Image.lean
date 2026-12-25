module

public import GITheory.Position.Batches.Mixed.Projection

@[expose] public section

/-!
# The recursive position image is a section

The complementary position permutation is determined by the original
outer permutation. The projection from the kernel of the cut map is
surjective onto the actual recursive subgroup. Passing to position
images therefore gives a quotient of a subgroup of the parent image.
-/

namespace GI.Position.Batches.Mixed

open Equiv

variable {S L R X Y : Type*} [Group S] [Group L] [Group R]

theorem image_section (f : L →* Perm X) (g : R →* Perm Y) (l : S →* L) (r : S →* R)
    (hr : Function.Surjective r) (h : (f.comp l).ker ≤ (g.comp r).ker) :
    IsSection f.range g.range := by
  let u := f.rangeRestrict.comp l
  let v := g.rangeRestrict.comp r
  have hk : u.rangeRestrict.ker ≤ v.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro s hs
    exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp
      (h (MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hs))))))
  let p : {q : S →* g.range // u.rangeRestrict.ker ≤ q.ker} := ⟨v,hk⟩
  refine ⟨u.range,u.rangeRestrict.liftOfSurjective u.rangeRestrict_surjective p,?_⟩
  intro z
  obtain ⟨s,rfl⟩ := g.rangeRestrict_surjective.comp hr z
  exact ⟨u.rangeRestrict s, u.rangeRestrict.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv u.rangeRestrict_surjective) p s⟩

namespace Layout

universe v

variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] (A : Layout G X ι) (B : Finset X)
  (η : L →* A.ambient) (i : S →* L) (hp : ∀ g, Stable ((η.comp i) g).val.outer B)

def retained : A.actual B (η.comp i) hp →* A.ambient :=
  (A.complement B).subtype.comp (A.actual B (η.comp i) hp).subtype

theorem position_section :
    IsSection (A.outer η).range
      (A.outer (A.retained B η i hp)).range := by
  let p := η.comp i
  let χ := A.observe B p hp
  apply image_section _ _ (i.comp χ.ker.subtype) (A.project B p hp).rangeRestrict
    (A.project B p hp).rangeRestrict_surjective
  intro g hg
  have he : (p g.val).val.outer = 1 := MonoidHom.mem_ker.mp hg
  apply MonoidHom.mem_ker.mpr
  change (p g.val * (A.part B p hp g).val⁻¹).val.outer = 1
  rw [A.remaining_eq]
  ext x
  change mask _ _ _ x = x
  by_cases hx : x ∈ Bᶜ
  · rw [mask_in _ hx,he,Perm.one_apply]
  · exact mask_out _ hx

end Layout
end GI.Position.Batches.Mixed

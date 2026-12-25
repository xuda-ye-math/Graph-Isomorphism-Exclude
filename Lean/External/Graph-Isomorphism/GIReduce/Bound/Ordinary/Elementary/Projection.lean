module

public import GIReduce.Bound.Ordinary.Elementary.Queue
public import GIReduce.Bound.Ordinary.Elementary.Image
public import GIReduce.Bound.Ordinary.Exact.Solver
public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# First projection and the available top

The full paired group remains the permutation cover throughout the
equation. Its first projection modulo the upper denominator controls
the linear action, even after a sequence of restricted subquotients.
The top degree, order and composition bound are inherited unchanged.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Tables
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]

namespace Entry

variable (e : Entry B U)

def first : e.frame.G →* j.cover.group :=
  (Pair.base _).comp ((MonoidHom.fst _ _).comp (listGroup e.pair.generators).subtype)

attribute [local instance] factorNormal

theorem trivial_of_upper (g : e.frame.G) (hg : e.first g ∈ U.group) :
    ∀ x, e.frame.action.act g x = x := by
  apply (e.frame.action.left_eq_one _).mp
  change (conjugate (B.factor U) e.site.left (B.characteristic U)).left g = 1
  erw [conjugate_left,MonoidHom.comp_apply,← MonoidHom.mem_ker,
    GI.Affine.representation_kernel]
  have hm : e.site.left g ∈ B.factor U :=
    Subgroup.mem_map_of_mem (QuotientGroup.mk' B.group) hg
  exact Subgroup.mem_centralizer_iff.mpr fun _ hx => setLike_mul_comm hx hm

end Entry

namespace Task

variable (q : Task B U k) (F : Frame j)

def first : q.leaf.frame.G →* j.cover.group := q.entry.first.comp q.leaf.source.embed

def upper : q.leaf.frame.G →* U.cover.denote := U.cover.project.comp q.first

def top : q.leaf.frame.G →* Perm F.degree := F.top.comp q.first

abbrev localImage := (q.top F).ker.map q.leaf.frame.action.left.rangeRestrict

instance localNormal : (q.localImage F).Normal :=
  (inferInstance : (q.top F).ker.Normal).map _ q.leaf.frame.action.left.rangeRestrict_surjective

theorem trivial_of_upper (g : q.leaf.frame.G) (hg : q.first g ∈ U.group) :
    ∀ x, q.leaf.frame.action.act g x = x :=
  q.leaf.source.factors _ (q.entry.trivial_of_upper _ hg)

theorem linear_kernel : q.upper.ker ≤ q.leaf.frame.action.left.ker := by
  intro g hg
  have hh : q.first g ∈ U.cover.project.ker := hg
  rw [U.cover.ker_project] at hh
  exact (q.leaf.frame.action.left_eq_one _).mpr (q.trivial_of_upper g hh)

theorem top_le : (q.top F).range ≤ F.top.range := by
  rintro _ ⟨g,rfl⟩
  exact ⟨q.first g,rfl⟩

theorem top_class (he : F.Exact) : GammaHat d (q.top F).range := by
  have hk : j.cover.denominator ≤ F.top.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict,show F.top.ker = F.kernel from he]
    exact F.full
  have ht : GammaHat d F.top.range := by
    apply GammaHat.of_surjective (j.cover.descend F.top.rangeRestrict hk) _ j.classBound
    intro y
    obtain ⟨g,hg⟩ := F.top.rangeRestrict_surjective y
    exact ⟨j.cover.project g,hg⟩
  exact GammaHat.of_injective (Subgroup.inclusion (q.top_le F))
    (Subgroup.inclusion_injective _) ht

theorem top_size (he : F.Exact) :
    Nat.clog 2 (Nat.card (q.top F).range) ≤ F.topLog := by
  apply Nat.clog_mono_right
  have h := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (q.top_le F))
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange F.top).toEquiv,
    show F.top.ker = F.kernel from he] at h
  exact h

end Task
end GI.Faithful.Ordinary.Elementary

module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Rows

@[expose] public section

/-!
# Reading a compact root permutation from a stage tag

The root tag stores an action on all points, padded by fixed
points. A sift gives a lift to the current subgroup. Restrict
its action to the two actual letter sets. Equality of kernels
makes this independent of the lift and proves injectivity.
-/

namespace GI.Faithful.Linked.Input.CompactRows

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a l : ℕ} {t : Input d m s k n G Q}
    (C : t.CompactRows a)

variable (i : Fin k) (z : GeneratorCoset (t.S.isotropy i))

def res := (C.action i).comp (t.S.inclusion i (t.groupAt i z))

abbrev tagMap (t : Input d m s k n G Q) (i : Fin k) (z : GeneratorCoset (t.S.isotropy i)) :=
  (t.S.tags i (t.groupAt i z)).rangeRestrict

theorem kernel_eq : (tagMap t i z).ker = (C.res i z).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,res,MonoidHom.comp_apply,C.silent,
    tagMap,t.S.tags_ker]
  exact and_iff_right (C.trivial _)

def tagLifts (t : Input d m s k n G Q) (i : Fin k) (z : GeneratorCoset (t.S.isotropy i)) :=
  Lifts.compute (t.cover.comp (t.S.inclusion i (t.groupAt i z))) (t.tagAction i z)
    (t.faithful.comp ((t.S.isotropy i).subtype_injective.comp (t.groupAt i z).subtype_injective))
    (t.tagAction_injective i z) (tagMap t i z) (t.current i z)

theorem rightInverse :
    Function.RightInverse (tagLifts t i z).pick (tagMap t i z) := by
  intro y
  apply (tagLifts t i z).maps
  rw [t.current_eq,Subgroup.map_top_of_surjective _ (MonoidHom.rangeRestrict_surjective _)]
  exact Subgroup.mem_top _

def read : t.tagsAt i z →* Perm (C.degree i) :=
  (tagMap t i z).liftOfRightInverseAux (tagLifts t i z).pick (rightInverse i z)
    (C.res i z) (C.kernel_eq i z).le

theorem read_apply (g : t.groupAt i z) : C.read i z (tagMap t i z g) = C.res i z g :=
  MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

theorem read_injective : Function.Injective (C.read i z) := by
  intro y w h
  obtain ⟨g,rfl⟩ := (rightInverse i z).surjective y
  obtain ⟨p,rfl⟩ := (rightInverse i z).surjective w
  rw [C.read_apply,C.read_apply,← mul_inv_eq_one,← map_inv,← map_mul,
    ← MonoidHom.mem_ker,← C.kernel_eq] at h
  rwa [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker]

end GI.Faithful.Linked.Input.CompactRows

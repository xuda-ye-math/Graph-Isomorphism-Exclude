module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Wreath
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# The visible linear image controls the local group

A commutator with an invisible element lies in the intersection of
the upper group and the global linear kernel. This intersection is
exactly the silent denominator. Thus all the local images below are
sections of the bounded linear image, even for unrestricted covers.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup
open scoped commutatorElement

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

omit [DecidableEq P] in
theorem linear_central (g : N.G) (hg : g ∈ N.action.left.ker) (a : N.G) (ha : a ∈ w.U) :
    w.q a * w.q g = w.q g * w.q a := by
  have ht : ⁅a,g⁆ ∈ w.U ⊓ N.action.left.ker :=
    commutator_le_inf _ _ (commutator_mem_commutator ha hg)
  rw [w.kernel] at ht
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr ht

def linearAt := N.action.left.rangeRestrict.comp (w.OrbitStab s O).subtype

theorem linearAt_kernel : (w.linearAt s O).ker ≤ (w.orbitAut s O).ker := by
  intro g hg
  have hl : g.val ∈ N.action.left.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  rw [MonoidHom.mem_ker,w.orbitAut_iff,w.orbit_central]
  exact fun j => (w.central_all_iff g.val).mpr (w.linear_central g.val hl) j.val

theorem orbit_section {Y : Type} [Group Y] (f : w.OrbitStab s O →* Y)
    (hk : (w.orbitAut s O).ker ≤ f.ker) : IsSection N.action.left.range f.range := by
  let L := w.linearAt s O
  have ht : L.rangeRestrict.ker ≤ f.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict,MonoidHom.ker_rangeRestrict]
    exact (w.linearAt_kernel s O).trans hk
  obtain ⟨q,hq⟩ := Simple.descend _ L.rangeRestrict_surjective _ ht
  refine ⟨L.range,q,?_⟩
  intro y
  obtain ⟨g,rfl⟩ := f.rangeRestrict_surjective y
  exact ⟨L.rangeRestrict g,hq g⟩

theorem orbitAut_class : GammaHat d (w.orbitAut s O).range :=
  N.bounded.section_of (w.orbit_section s O _ le_rfl)

theorem orbitConjugation_class : GammaHat d (w.orbitConjugation s O).range :=
  N.bounded.section_of (w.orbit_section s O _ (w.orbitAut_kernel s O).le)

end GI.Vector.Affine.Job.Seed

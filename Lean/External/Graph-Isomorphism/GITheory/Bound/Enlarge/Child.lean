module

public import GITheory.Bound.Enlarge.Coarsen

@[expose] public section

/-!
# Row groups in the restoration quotient

The top kernel of the enlarged group is a product of patch groups.
Passing to the denominator quotient leaves each coordinate generated
by the single original row projection. Its kernel contains every
individually available lift.
-/

namespace GI.Faithful.Linked.Projection

variable {G Q I X : Type*} [Group G] [Group Q] [DecidableEq I] (P : Projection G Q I X)

abbrev quotient := QuotientGroup.mk' P.denominator

def child (i : I) := P.quotient.comp (P.embedAt i)

def slot (i : I) := P.quotient.comp (P.read.ker.subtype.comp (P.patch i))

theorem child_range (i : I) : (P.child i).range = (P.slot i).range := by
  simp only [child,slot,embedAt,MonoidHom.range_comp,P.patch_range]

theorem quotient_eq (g : P.hull) : P.quotient g = 1 ↔ g ∈ P.denominator := by
  rw [← MonoidHom.mem_ker,quotient,QuotientGroup.ker_mk']

theorem slot_ker (i : I) (g : P.read.ker) :
    P.slot i g = 1 ↔ (P.patch i g).val ∈ P.lift.range := by
  change P.quotient (P.patch i g).val = 1 ↔ _
  rw [P.quotient_eq,P.val_available,P.available_patch]

theorem child_ker (i : I) (g : P.top.ker) :
    P.child i g = 1 ↔ (P.localImage i g).val ∈ P.lift.range := P.slot_ker i (P.prior g)

theorem child_null (i : I) : P.original.null i ≤ (P.child i).ker := by
  rw [← P.localImage_ker]
  intro g hg
  apply (P.child_ker _ _).mpr
  change P.localImage i g = 1 at hg
  rw [hg,Subgroup.coe_one]
  exact Subgroup.one_mem _

theorem child_supported (i : I) (g : P.top.ker) (hg : g.val ∈ P.original.supported i) :
    g ∈ (P.child i).ker := by
  apply (P.child_ker _ _).mpr
  rw [localImage,MonoidHom.comp_apply,P.supported_patch i g.val hg]
  exact ⟨g.val,rfl⟩

theorem slot_separate (g : P.read.ker) :
    (∀ i, P.slot i g = 1) ↔ P.quotient g.val = 1 := by
  simp only [P.slot_ker,P.quotient_eq,P.val_available]
  rfl

theorem slot_conjugate (g : P.hull) (y : P.read.ker) (i : I) :
    P.slot (P.rows (P.read g) i) (MulAut.conjNormal g y) =
      P.quotient g * P.slot i y * (P.quotient g)⁻¹ := by
  change P.quotient (P.patch _ _).val = _ * P.quotient (P.patch i y).val * _
  rw [P.patch_conj,MulAut.conjNormal_apply,map_mul,map_mul,map_inv]

end GI.Faithful.Linked.Projection

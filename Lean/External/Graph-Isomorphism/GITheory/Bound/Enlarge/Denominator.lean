module

public import GITheory.Bound.Enlarge.Conjugate

@[expose] public section

/-!
# Quotient by the independently available old actions

The denominator consists of the kernel elements whose individual
patches all belong to the original image. It is normal even in the
enlarged group. Its entire product is already in the original image,
so restoring membership modulo it is exact.
-/

namespace GI.Faithful.Linked.Projection

variable {G Q I X : Type*} [Group G] [Group Q] [DecidableEq I] (P : Projection G Q I X)

def available : Subgroup P.read.ker where
  carrier := {y | ∀ i, (P.patch i y).val ∈ P.lift.range}
  one_mem' := by
    intro i
    rw [map_one,Subgroup.coe_one]
    exact Subgroup.one_mem _
  mul_mem' := by
    intro x y hx hy i
    rw [map_mul,Subgroup.coe_mul]
    exact P.lift.range.mul_mem (hx i) (hy i)
  inv_mem' := by
    intro x hx i
    rw [map_inv,Subgroup.coe_inv]
    exact P.lift.range.inv_mem (hx i)

theorem available_patch {y : P.read.ker} (i : I) :
    P.patch i y ∈ P.available ↔ (P.patch i y).val ∈ P.lift.range := by
  constructor
  · intro h
    have he := h i
    rwa [P.patch_idempotent] at he
  intro h j
  by_cases hj : j = i
  · subst j
    rwa [P.patch_idempotent]
  rw [P.patch_other i j (Ne.symm hj),Subgroup.coe_one]
  exact Subgroup.one_mem _

theorem available_conj (g : P.hull) {y : P.read.ker} (hy : y ∈ P.available) :
    MulAut.conjNormal g y ∈ P.available := by
  intro j
  obtain ⟨i,rfl⟩ := (P.rows (P.read g)).surjective j
  obtain ⟨u,hu⟩ := P.replay_conj i g y
  rw [P.patch_conj,hu,MulAut.conjNormal_apply]
  have h : P.lift u ∈ P.lift.range := ⟨u,rfl⟩
  exact P.lift.range.mul_mem (P.lift.range.mul_mem h (hy i)) (P.lift.range.inv_mem h)

def denominator : Subgroup P.hull := P.available.map P.read.ker.subtype

instance normal : P.denominator.Normal where
  conj_mem := by
    rintro _ ⟨y,hy,rfl⟩ g
    exact ⟨_,P.available_conj g hy,MulAut.conjNormal_apply _ _⟩

theorem denominator_le : P.denominator ≤ P.read.ker := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

theorem val_available (y : P.read.ker) : y.val ∈ P.denominator ↔ y ∈ P.available :=
  ⟨by rintro ⟨z,hz,he⟩; exact (Subtype.ext he : z = y) ▸ hz, fun h => ⟨y,h,rfl⟩⟩

theorem denominator_le_original [Finite I] : P.denominator ≤ P.lift.range := by
  rintro _ ⟨y,hy,rfl⟩
  exact P.assemble (P.lift.range.comap P.read.ker.subtype) y hy

theorem patch_criterion [Finite I] (y : P.read.ker) :
    y.val ∈ P.denominator ↔ ∀ i, (P.patch i y).val ∈ P.denominator := by
  rw [P.val_available]
  exact ⟨fun h i => (P.val_available _).mpr ((P.available_patch i).mpr (h i)),
    fun h i => P.denominator_le_original (h i)⟩

end GI.Faithful.Linked.Projection

module

public import GITheory.Group.Height.Outer.PSL2.Field
public import GITheory.Group.Height.Outer.PSL2.Normalize.Pair
public import GITheory.Group.Simple.Outer

@[expose] public section

/-!
# The quotient map from the opposite-pair stabilizer

Every outer class is represented in the pair stabilizer. Its action
on the first root group already determines its entire action, since
the two scalings are related by the Weyl identity.
-/

noncomputable section

namespace GI.Height.OuterBudget.RankTwo

open GI.Simple
open scoped MatrixGroups

variable {F : Type*} [Field F] [Finite F]

theorem first_ext {e f : pair F} (h : ∀ x, first e x = first f x) : e = f := by
  apply Subtype.ext
  apply RankTwo.ext
  · intro x
    rw [on_upper,on_upper,h]
  intro x
  rw [on_lower,on_lower]
  apply congrArg
  apply mul_left_cancel₀ (pow_ne_zero 2 (first_one_ne e))
  rw [← first_second,h 1,← first_second,h]

def project (F : Type*) [Field F] [Finite F] : pair F →* Outer PSL(2,F) :=
  (QuotientGroup.mk' (inner PSL(2,F))).comp (pair F).subtype

theorem project_onto (F : Type*) [Field F] [Finite F] :
    Function.Surjective (project F) := by
  intro x
  obtain ⟨e,rfl⟩ := QuotientGroup.mk'_surjective (inner PSL(2,F)) x
  obtain ⟨g,hg⟩ := normalize e
  refine ⟨⟨MulAut.conj g * e,hg⟩,?_⟩
  let p := QuotientGroup.mk' (inner PSL(2,F))
  change p (MulAut.conj g * e) = p e
  have h : p (MulAut.conj g) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g,rfl⟩
  rw [map_mul,h,one_mul]

theorem scalar_kernel {e : pair F} (h : e ∈ (fieldMap F).ker) (x : F) :
    first e x = x * first e 1 := by
  have he : normalized e = 1 := MonoidHom.mem_ker.mp h
  rw [first_normalized e x,he,RingAut.one_apply]

theorem kernel_commute {e f : pair F} (he : e ∈ (fieldMap F).ker)
    (hf : f ∈ (fieldMap F).ker) : e * f = f * e := by
  apply first_ext
  intro x
  rw [first_mul,first_mul,scalar_kernel he (first f x),scalar_kernel hf (first e x),
    scalar_kernel hf x,scalar_kernel he x]
  ring

theorem pair_derived (F : Type*) [Field F] [Finite F] : Subgroup.derivedSeries (pair F) 2 = ⊥ := by
  have h : Subgroup.derivedSeries (pair F) 1 ≤ (fieldMap F).ker := by
    rw [Subgroup.derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro e _ f _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact field_commute _ _
  rw [Subgroup.derivedSeries_succ,Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro e he
  exact Subgroup.mem_centralizer_iff.mpr fun _ hf => kernel_commute (h hf) (h he)

theorem outer_derived_two (F : Type*) [Field F] [Finite F] :
    Subgroup.derivedSeries (Outer PSL(2,F)) 2 = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (project_onto F),pair_derived,Subgroup.map_bot]

end GI.Height.OuterBudget.RankTwo

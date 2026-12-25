module

public import GITheory.Group.Height.Outer.Opposite.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup

@[expose] public section

/-!
# Fixing successive layers of a subgroup

A derived subgroup acts trivially on a stable set if the preceding
subgroup acts there by commuting maps. In particular, one more
derived step suffices when all discrepancies are in an abelian
subgroup fixed pointwise. No normality in the ambient group is needed.
-/

namespace GI.Height.OuterBudget.Opposite

variable {G : Type*} [Group G] {A : Subgroup (MulAut G)} {d : ℕ}

theorem fixed_next {S : Set G}
    (stable : ∀ a ∈ Subgroup.derivedSeries A d, ∀ x ∈ S, a.val x ∈ S)
    (comm : ∀ a ∈ Subgroup.derivedSeries A d, ∀ b ∈ Subgroup.derivedSeries A d,
      ∀ x ∈ S, a.val (b.val x) = b.val (a.val x))
    (c : A) (hc : c ∈ Subgroup.derivedSeries A (d+1)) : ∀ x ∈ S, c.val x = x := by
  have h : Subgroup.derivedSeries A (d+1) ≤ fixingSubgroup A S := by
    rw [Subgroup.derivedSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    rw [mem_fixingSubgroup_iff,commutatorElement_def]
    intro x hx
    change a.val (b.val ((a⁻¹).val ((b⁻¹).val x))) = x
    rw [comm a ha b hb _ (stable _ ((Subgroup.derivedSeries A d).inv_mem ha) _
      (stable _ ((Subgroup.derivedSeries A d).inv_mem hb) x hx))]
    change b.val (a.val (a.val.symm (b.val.symm x))) = x
    rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact (mem_fixingSubgroup_iff A).mp (h hc)

theorem abelian_step {U Z : Subgroup G} [IsMulCommutative Z] (hz : Z ≤ U)
    (fixed : ∀ a ∈ Subgroup.derivedSeries A d, ∀ z ∈ Z, a.val z = z)
    (lift : ∀ a ∈ Subgroup.derivedSeries A d, ∀ x ∈ U, ∃ z ∈ Z, a.val x = x * z)
    (c : A) (hc : c ∈ Subgroup.derivedSeries A (d+1)) : ∀ x ∈ U, c.val x = x := by
  apply fixed_next (S := (U : Set G)) _ _ c hc
  · intro a ha x hx
    obtain ⟨z,hz',he⟩ := lift a ha x hx
    rw [he]
    exact U.mul_mem hx (hz hz')
  intro a ha b hb x hx
  obtain ⟨v,hv,he⟩ := lift a ha x hx
  obtain ⟨w,hw,hf⟩ := lift b hb x hx
  rw [he,hf,map_mul,map_mul,fixed a ha w hw,fixed b hb v hv,he,hf,
    mul_assoc,mul_assoc,setLike_mul_comm hv hw]

end GI.Height.OuterBudget.Opposite

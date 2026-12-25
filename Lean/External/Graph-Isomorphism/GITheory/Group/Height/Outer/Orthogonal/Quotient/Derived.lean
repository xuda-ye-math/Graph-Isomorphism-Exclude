module

public import GITheory.Group.Height.Outer.Orthogonal.Quotient.Block
public import GITheory.Group.Height.Outer.Orthogonal.Quotient.Scalar
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Four derived steps for a regular orthogonal cover

The action on at most three cosets accounts for two steps. The remaining
commutators have coordinate actions equal to isometries times scalars.
Two such actions commute modulo the derived orthogonal group, which
already acts by inner automorphisms.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}
    (hr : Regular R) (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))

open scoped commutatorElement

theorem derived_two_le_of_index {G : Type*} [Group G] [Finite G]
    (U : Subgroup G) (h : U.index ≤ 3) : Subgroup.derivedSeries G 2 ≤ U := by
  classical
  rw [U.index_eq_card] at h
  let X := G ⧸ U
  let _ := Fintype.ofFinite X
  have h₁ : Subgroup.derivedSeries (Equiv.Perm X) 1 ≤ alternatingGroup X :=
    alternatingGroup.commutator_perm_le
  have h₂ : Subgroup.derivedSeries (Equiv.Perm X) 2 = ⊥ := by
    apply le_bot_iff.mp
    apply (Subgroup.commutator_mono h₁ h₁).trans
    exact le_of_eq (Subgroup.commutator_self_eq_bot_iff.mpr
      (alternatingGroup.isMulCommutative_of_card_le_three h))
  have hk := Subgroup.map_derivedSeries_le_derivedSeries (MulAction.toPermHom G X) 2
  rw [h₂,le_bot_iff,Subgroup.map_eq_bot_iff,← U.normalCore_eq_ker] at hk
  exact hk.trans U.normalCore_le

variable [IsSimpleGroup T] (hsize : 16 < Nat.card F ∨ 5 ≤ Module.finrank F Z)

include hr hq hk hsize

theorem projected_commute (a b c d : pair hr q) :
    Commute (project hr q ⁅a,b⁆) (project hr q ⁅c,d⁆) := by
  obtain ⟨s,g,hg,hx⟩ := commutator_isometric hr q hq hk hsize a b
  obtain ⟨t,f,hf,hy⟩ := commutator_isometric hr q hq hk hsize c d
  change project hr q ⁅a,b⁆ * project hr q ⁅c,d⁆ = _
  rw [← map_mul,← map_mul]
  apply same_outer_of_block hr q hq hk _ _ (Subgroup.commutator_mem_commutator hg hf)
  intro x
  have he : ⁅g,f⁆ (f (g x)) = g (f x) := by
    rw [← mul_apply_eq_comp f g,← mul_apply_eq_comp,commutatorElement_def,
      mul_assoc (g*f) g⁻¹ f⁻¹,← mul_inv_rev,inv_mul_cancel_right]
    rfl
  rw [coord_mul,coord_mul,hx,hy,hy,hx,map_smul g,map_smul f,map_smul ⁅g,f⁆,
    map_smul ⁅g,f⁆,he,smul_comm]

theorem commutator_image_abelian :
    IsMulCommutative ((commutator (pair hr q)).map (project hr q)) := by
  rw [commutator_eq_closure,MonoidHom.map_closure]
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
  obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp hx
  obtain ⟨c,d,rfl⟩ := mem_commutatorSet_iff.mp hy
  exact projected_commute hr q hq hk hsize _ _ _ _

theorem outer_derived [Finite T] : Subgroup.derivedSeries (Outer T) 4 = ⊥ := by
  have h₂ : Subgroup.derivedSeries (Outer T) 2 ≤ (⊤ : Subgroup (pair hr q)).map (project hr q) := by
    rw [Subgroup.map_top]
    exact derived_two_le_of_index _ (project_index hr q hq hk)
  have h₃ : Subgroup.derivedSeries (Outer T) 3 ≤ (commutator (pair hr q)).map (project hr q) :=
    Subgroup.commutator_le_map_commutator h₂ h₂
  apply le_bot_iff.mp
  exact (Subgroup.commutator_mono h₃ h₃).trans (le_of_eq
    (Subgroup.commutator_self_eq_bot_iff.mpr (commutator_image_abelian hr q hq hk hsize)))

end GI.Height.OuterBudget.Quad

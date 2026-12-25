module

public import GITheory.Group.Height.Outer.PSL2.Quotient

@[expose] public section

/-!
# The projective plane inside a central image of SL₂

The center of the image pulls back to the center of SL₂. To see this,
lift commutation with elementary transvections and use generation.
This identifies the quotient of the image by its center with PSL₂,
including over the fields of orders two and three.
-/

noncomputable section

namespace GI.Height.OuterBudget.Unitary.RankAction

open Matrix GI.LinearRoot
open scoped MatrixGroups

variable {k T : Type*} [Field k] [Finite k] [Group T]
variable (p : SL(2,k) →* T) (hp : p.ker ≤ Subgroup.center SL(2,k))

def quotient : SL(2,k) →* (p.range ⧸ Subgroup.center p.range) :=
  (QuotientGroup.mk' _).comp p.rangeRestrict

omit [Finite k] in
include hp in
private theorem project_eq {g h : SL(2,k)} (hgh : p g = p h) :
    proj (Fin 2) k g = proj (Fin 2) k h := by
  apply QuotientGroup.eq.mpr
  exact hp (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,hgh,inv_mul_cancel]))

include hp in
theorem kernel : (quotient p).ker = Subgroup.center SL(2,k) := by
  ext g
  change QuotientGroup.mk' (Subgroup.center p.range) (p.rangeRestrict g) = 1 ↔ _
  refine (QuotientGroup.eq_one_iff (p.rangeRestrict g)).trans ?_
  constructor
  · intro hg
    apply Subgroup.mem_center_iff.mpr
    intro h
    suffices Commute g h from this.eq.symm
    apply SL2.transvection_induction (fun a => Commute g a) _
      (fun _ _ ha hb => ha.mul_right hb) h
    intro i j hij x
    apply commute_lift
    show proj (Fin 2) k g * _ = _ * proj (Fin 2) k g
    rw [← map_mul,← map_mul]
    apply project_eq p hp
    rw [map_mul,map_mul]
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hg (p.rangeRestrict _))).symm
  intro hg
  apply Subgroup.mem_center_iff.mpr
  intro h
  obtain ⟨x,rfl⟩ := p.rangeRestrict_surjective h
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hg x]

def projective : PSL(2,k) ≃* (p.range ⧸ Subgroup.center p.range) :=
  (QuotientGroup.quotientMulEquivOfEq (kernel p hp).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (quotient p)
      ((QuotientGroup.mk'_surjective _).comp p.rangeRestrict_surjective))

theorem projective_apply (g : SL(2,k)) :
    projective p hp (proj (Fin 2) k g) =
      QuotientGroup.mk' (Subgroup.center p.range) (p.rangeRestrict g) := rfl

include hp in
/-- Restrict the given automorphism to the range, then divide out its center. -/
theorem descend (e : MulAut T) (he : ∀ x ∈ p.range, e x ∈ p.range)
    (hi : ∀ x ∈ p.range, e⁻¹ x ∈ p.range) :
    ∃ d : MulAut PSL(2,k), ∀ g h : SL(2,k), e (p g) = p h →
      d (proj (Fin 2) k g) = proj (Fin 2) k h := by
  let a : MulAut p.range :=
    { toFun := fun x => ⟨e x,he x x.property⟩
      invFun := fun x => ⟨e⁻¹ x,hi x x.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul e x.val y.val) }
  let b := QuotientGroup.congr _ _ a (Subgroup.map_center_eq a)
  let w := projective p hp
  refine ⟨w.trans (b.trans w.symm),?_⟩
  intro g h heq
  change w.symm (b (w _)) = _
  apply w.symm_apply_eq.mpr
  have ha : a (p.rangeRestrict g) = p.rangeRestrict h := Subtype.ext heq
  change QuotientGroup.mk' (Subgroup.center p.range) (a (p.rangeRestrict g)) =
    QuotientGroup.mk' (Subgroup.center p.range) (p.rangeRestrict h)
  rw [ha]

end GI.Height.OuterBudget.Unitary.RankAction

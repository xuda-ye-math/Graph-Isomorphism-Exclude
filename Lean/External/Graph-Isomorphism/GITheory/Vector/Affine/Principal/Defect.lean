module

public import GITheory.Vector.Affine.Principal.ProjectiveAction

@[expose] public section

/-!
# The scalar discrepancy as a character

An element centralizing the projective layer acts by scalar multiples
on the lifted subgroup. The discrepancies define a character on the
projective image itself, with values in the original commutant units.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open scoped commutatorElement

def scalarRep : ρ.adjoint.left.ker →* ρ.intertwiners ⊤ where
  toFun g := ⟨ρ.act g.val⁻¹,(ρ.adjoint_ker _).mp (ρ.adjoint.left.ker.inv_mem g.property)⟩
  map_one' := Subtype.ext (by change ρ.act 1⁻¹ = 1; rw [inv_one,ρ.act_one_op])
  map_mul' g h := Subtype.ext (by
    change ρ.act (g.val*h.val)⁻¹ = ρ.act g.val⁻¹ * ρ.act h.val⁻¹
    rw [mul_inv_rev,ρ.act_mul_op])

theorem scalarRep_eq_one (g : ρ.adjoint.left.ker) :
    ρ.scalarRep g = 1 ↔ ρ.left g.val = 1 :=
  ⟨fun h => LinearEquiv.ext fun v => LinearMap.congr_fun (congrArg Subtype.val h) v,
    fun h => Subtype.ext (LinearMap.ext fun v => DFunLike.congr_fun h v)⟩

variable {J : Subgroup G} [J.Normal] (g : (ρ.onProjected J).ker)

theorem discrepancy_mem (u : J) : ⁅g.val,u.val⁆ ∈ ρ.adjoint.left.ker := by
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (ρ.onProjected_ker _ _).mp g.property _ u.property

def discrepancy : J →* ρ.intertwiners ⊤ where
  toFun u := ρ.scalarRep ⟨_,ρ.discrepancy_mem g u⟩
  map_one' := by
    apply (ρ.scalarRep_eq_one _).mpr
    simp
  map_mul' u v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    have he : ⁅g.val,u.val*v.val⁆ =
        ⁅g.val,u.val⁆ * (u.val * ⁅g.val,v.val⁆ * u.val⁻¹) := by
      simp only [commutatorElement_def]
      group
    have hc := (ρ.central_iff _).mp (ρ.discrepancy_mem g v) u.val
    have hh : ρ.left ⁅g.val,u.val*v.val⁆ = ρ.left ⁅g.val,u.val⁆ * ρ.left ⁅g.val,v.val⁆ := by
      rw [he,map_mul,map_mul,map_mul,map_inv,← hc,mul_inv_cancel_right]
    exact DFunLike.congr_fun hh z

theorem discrepancy_iff (u : J) :
    ρ.discrepancy g u = 1 ↔ ρ.left g.val * ρ.left u.val = ρ.left u.val * ρ.left g.val := by
  change ρ.scalarRep ⟨_,ρ.discrepancy_mem g u⟩ = 1 ↔ _
  rw [ρ.scalarRep_eq_one]
  exact (map_commutatorElement ρ.left g.val u.val).symm ▸ commutatorElement_eq_one_iff_mul_comm

theorem discrepancy_trivial : (ρ.projected J).rangeRestrict.ker ≤ (ρ.discrepancy g).toHomUnits.ker := by
  intro u hu
  have hx : ρ.adjoint.left u.val = 1 :=
    congrArg Subtype.val (show (ρ.projected J).rangeRestrict u = 1 from hu)
  apply Units.ext
  exact (ρ.discrepancy_iff g u).mpr ((ρ.central_iff _).mp hx _).symm

noncomputable def defect : (ρ.projected J).range →* ρ.ScalarUnit :=
  (ρ.projected J).rangeRestrict.liftOfSurjective (ρ.projected J).rangeRestrict_surjective
    ⟨(ρ.discrepancy g).toHomUnits,ρ.discrepancy_trivial g⟩

theorem defect_apply (u : J) :
    (ρ.defect g ((ρ.projected J).rangeRestrict u)).val = ρ.discrepancy g u :=
  congrArg Units.val ((ρ.projected J).rangeRestrict.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (ρ.projected J).rangeRestrict_surjective)
    ⟨(ρ.discrepancy g).toHomUnits,ρ.discrepancy_trivial g⟩ u)

end GI.FiniteAlgebra.LinearRight

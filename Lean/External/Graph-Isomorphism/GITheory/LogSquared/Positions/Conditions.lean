module

public import GITheory.LogSquared.Positions.Movement

@[expose] public section

/-!
# The two pointwise tests defining a frame subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Movement
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G)

def dual : LinearRight E G (Dual E V) where
  act g := (ρ.act g⁻¹).dualMap
  act_one f := LinearMap.ext fun v => by
    change f (ρ.act (1 : G)⁻¹ v) = f v
    rw [inv_one,ρ.act_one]
  act_mul g h f := LinearMap.ext fun v => by
    change f (ρ.act (g*h)⁻¹ v) = f (ρ.act g⁻¹ (ρ.act h⁻¹ v))
    rw [mul_inv_rev,ρ.act_mul]

def pointwise (U : Submodule E V) : Subgroup G where
  carrier := {g | ∀ v ∈ U, ρ.act g v = v}
  one_mem' v _ := ρ.act_one v
  mul_mem' hg hh v hv := by rw [ρ.act_mul,hg v hv,hh v hv]
  inv_mem' := by
    intro g hg v hv
    apply (ρ.bijective g).injective
    rw [← ρ.act_mul,inv_mul_cancel,ρ.act_one,hg v hv]

theorem pointwise_le (U : Submodule E V) : Y ≤ pointwise ρ U ↔ U ≤ fixed ρ Y :=
  ⟨fun h x hx _ hg => h hg x hx,fun h g hg _ hx => h hx g hg⟩

theorem dual_iff (g : G) (f : Dual E V) :
    (dual ρ).act g f = f ↔ ∀ v, f (ρ.act g v - v) = 0 := by
  constructor
  · intro h v
    have he : f (ρ.act g⁻¹ (ρ.act g v)) = f (ρ.act g v) :=
      DFunLike.congr_fun h _
    rw [← ρ.act_mul,mul_inv_cancel,ρ.act_one] at he
    rw [map_sub,he,sub_self]
  intro h
  apply LinearMap.ext
  intro v
  have he := h (ρ.act g⁻¹ v)
  rw [map_sub,← ρ.act_mul,inv_mul_cancel,ρ.act_one] at he
  exact (sub_eq_zero.mp he).symm

theorem dual_fixed :
    fixed (dual ρ) Y = (differences ρ Y).dualAnnihilator := by
  ext f
  rw [fixed_iff,Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    have he : differences ρ Y ≤ LinearMap.ker f :=
      (differences_le ρ Y _).mpr fun g hg => (dual_iff ρ g f).mp (h g hg)
    exact fun _ hx => he hx
  exact fun h g hg => (dual_iff ρ g f).mpr fun v => h _ (difference ρ Y hg v)

variable (U : Submodule E V) (B : Submodule E (Dual E V))

def tested := pointwise (dual ρ) U.dualAnnihilator ⊓ pointwise ρ B.dualCoannihilator

theorem test_iff :
    Y ≤ tested ρ U B ↔ differences ρ Y ≤ U ∧ B.dualCoannihilator ≤ fixed ρ Y := by
  rw [tested,le_inf_iff,pointwise_le,dual_fixed,pointwise_le]
  refine and_congr_left fun _ => ⟨fun h => ?_,Submodule.dualAnnihilator_anti⟩
  have he := (Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.mp h)
  rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at he

end Movement

end GI.LogSquared.Positions
end


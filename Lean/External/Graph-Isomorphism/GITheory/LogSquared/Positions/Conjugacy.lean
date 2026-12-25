module

public import GITheory.LogSquared.Positions.Join

@[expose] public section

/-!
# Conjugation invariance of movement and normality of the perfect join
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Movement
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G)

variable (g : G)

theorem differences_conj :
    differences ρ (Y.map (MulAut.conj g).toMonoidHom) ≤
      (differences ρ Y).map (ρ.act g⁻¹) := by
  apply (differences_le _ _ _).mpr
  rintro _ ⟨y,hy,rfl⟩ v
  refine ⟨_,difference ρ Y hy (ρ.act g v),?_⟩
  change ρ.act g⁻¹ _ = ρ.act (g*y*g⁻¹) v - v
  rw [map_sub,ρ.act_mul,ρ.act_mul,← ρ.act_mul g g⁻¹,mul_inv_cancel,ρ.act_one]

theorem fixed_conj :
    (fixed ρ Y).map (ρ.act g⁻¹) ≤ fixed ρ (Y.map (MulAut.conj g).toMonoidHom) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  change ρ.act (g*y*g⁻¹) (ρ.act g⁻¹ x) = _
  rw [ρ.act_mul,ρ.act_mul,← ρ.act_mul g⁻¹ g,inv_mul_cancel,ρ.act_one,hx y hy]

variable [FiniteDimensional E V]

theorem conj_le : amount ρ (Y.map (MulAut.conj g).toMonoidHom) ≤ amount ρ Y := by
  have h (W : Submodule E V) : finrank E (W.map (ρ.act g⁻¹)) = finrank E W :=
    (LinearEquiv.ofBijective _ (ρ.bijective g⁻¹)).finrank_map_eq W
  have hu := Submodule.finrank_mono (differences_conj ρ Y g)
  have hv := Submodule.finrank_mono (fixed_conj ρ Y g)
  rw [h] at hu hv
  rw [amount_eq,amount_eq]
  omega

theorem conj_eq : amount ρ (Y.map (MulAut.conj g).toMonoidHom) = amount ρ Y := by
  have h := conj_le ρ (Y.map (MulAut.conj g).toMonoidHom) g⁻¹
  have he : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    ext x
    change g⁻¹ * (g*x*g⁻¹) * (g⁻¹)⁻¹ = x
    group
  rw [Subgroup.map_map,he,Subgroup.map_id] at h
  exact le_antisymm (conj_le ρ Y g) h

end Movement

namespace Named
variable {G I : Type} [Group G] (A : Named G I)
variable [Fintype I]

theorem movement_conj (Y : Subgroup G) (g : G) :
    A.movement (Y.map (MulAut.conj g).toMonoidHom) = A.movement Y :=
  Finset.sum_congr rfl fun i _ => Movement.conj_eq (A.action i) Y g

instance normal (r : ℕ) : (A.core r).Normal where
  conj_mem x hx g := by
    suffices A.core r ≤ (A.core r).comap (MulAut.conj g).toMonoidHom from this hx
    refine iSup_le fun Y => iSup_le fun hy => Subgroup.map_le_iff_le_comap.mp
      (A.into_core ⟨?_,?_⟩)
    · have _ := hy.1
      exact Group.IsPerfect.map _
    rw [A.movement_conj]
    exact hy.2

end Named

end GI.LogSquared.Positions
end


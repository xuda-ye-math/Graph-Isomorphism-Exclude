module

public import GITheory.LogSquared.Positions.MoveSlice

@[expose] public section

/-!
# Reverse annihilator intervals for the covector part of movement
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}

theorem preserves_dual (h : Preserves ρ Y W) :
    Preserves (dual ρ) Y W.dualAnnihilator := by
  intro g hg f hf
  rw [Submodule.mem_dualAnnihilator] at hf ⊢
  exact fun x hx => hf _ (h _ (Y.inv_mem hg) _ hx)

theorem silent_dual (h : Silent ρ Y U W) :
    Silent (dual ρ) Y W.dualAnnihilator U.dualAnnihilator := by
  intro g hg f hf
  rw [Submodule.mem_dualAnnihilator] at hf ⊢
  intro x hx
  change f (ρ.act g⁻¹ x) - f x = 0
  rw [← map_sub]
  exact hf _ (h _ (Y.inv_mem hg) _ hx)

theorem cofixed : (differences (dual ρ) Y).dualCoannihilator = fixed ρ Y := by
  ext x
  rw [Submodule.mem_dualCoannihilator, fixed_iff]
  constructor
  · intro h g hg
    have he : ρ.act g x - x ∈ (⊤ : Submodule E (Dual E V)).dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]
      intro f _
      have hz := h _ (difference (dual ρ) Y (Y.inv_mem hg) f)
      change f (ρ.act (g⁻¹)⁻¹ x) - f x = 0 at hz
      rwa [inv_inv,← map_sub] at hz
    rw [← Submodule.dualAnnihilator_bot,
      Subspace.dualAnnihilator_dualCoannihilator_eq] at he
    exact sub_eq_zero.mp he
  intro h
  have he : differences (dual ρ) Y ≤ LinearMap.ker ((Dual.eval E V) x) := by
    apply (differences_le _ _ _).mpr
    intro g hg f
    change f (ρ.act g⁻¹ x) - f x = 0
    rw [h _ (Y.inv_mem hg),sub_self]
  exact fun _ hf => he hf

theorem covectors [FiniteDimensional E V] :
    (fixed ρ Y).dualAnnihilator = differences (dual ρ) Y := by
  rw [← cofixed ρ Y,Subspace.dualCoannihilator_dualAnnihilator_eq]

end Movement

end GI.LogSquared.Positions
end


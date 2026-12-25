module

public import GIReduce.LogSquared.Positions.TreePassiveRoundScreened

@[expose] public section

/-!
# Commutation modulo the radical lifts to exact commutation for a perfect axis
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
open scoped commutatorElement
variable {Q T H : Type} [Group Q] [Group T] [Group H]

theorem lifts_commute (π : Q →* T) (f : H →* Q) [Group.IsPerfect H]
    (central : ∀ x, ∀ z ∈ π.ker, Commute (f x) z) (B : Subgroup Q)
    (apart : ∀ x, ∀ y ∈ B, Commute (π (f x)) (π y)) :
    ∀ x, ∀ y ∈ B, Commute (f x) y := by
  have h : ⁅f.range,B⁆ ≤ π.ker := by
    apply commutator_le.mpr
    rintro _ ⟨x,rfl⟩ y hy
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact apart x y hy
  have hc : π.ker ≤ centralizer (f.range : Set Q) := by
    intro z hz
    apply mem_centralizer_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact central x z hz
  have _ : Group.IsPerfect f.range :=
    Group.IsPerfect.ofSurjective (f := f.rangeRestrict) f.rangeRestrict_surjective
  have he : ⁅f.range,B⁆ = ⊥ := by
    conv_lhs => lhs; rw [← commutator_eq_self (H := f.range)]
    apply commutator_commutator_eq_bot_of_rotate
    · exact commutator_eq_bot_iff_le_centralizer.mpr (h.trans hc)
    rw [commutator_comm B]
    exact commutator_eq_bot_iff_le_centralizer.mpr (h.trans hc)
  intro x y hy
  exact (mem_centralizer_iff.mp
    (commutator_eq_bot_iff_le_centralizer.mp he ⟨x,rfl⟩) y hy).symm

end Passive

end Mixed
end GI.LogSquared.Positions
end

